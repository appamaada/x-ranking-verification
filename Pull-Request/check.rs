//! Compare X's published scorer with the change proposed in xai-org/x-algorithm#310.
//! check.sh compiles the three crates used here from X's source. All feeds are
//! synthetic and every run draws the same ones.

const FEEDS: u64 = 2_000_000;

struct Random(u64);

impl Random {
    /// A whole number from 0 up to but not including n.
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 8) % n
    }
    fn unit(&mut self) -> f64 {
        self.below(1 << 40) as f64 / (1u64 << 40) as f64
    }
    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len() as u64) as usize]
    }
}

#[derive(Clone, Default)]
struct Post {
    author: u64,
    followed: Option<bool>,
    reply: bool,
    repost: bool,
    start: Option<f64>,
    favorite: Option<f64>,
    reply_score: Option<f64>,
    report: Option<f64>,
    dwell: Option<f64>,
    bonus: f64,
    lift: Option<u32>,
}

#[derive(Clone)]
struct Settings {
    switch: bool,
    diversity: bool,
    decay: f64,
    floor: f64,
    cut_replies_and_reposts: bool,
    pre_offset: bool,
    multiplicative: bool,
    cut: f64,
    followed_factors: Option<(f64, f64)>,
    other_factors: Option<(f64, f64)>,
}

/// X's published defaults for the main For You feed.
fn defaults(switch: bool) -> Settings {
    Settings {
        switch,
        diversity: true,
        decay: 0.5,
        floor: 0.25,
        cut_replies_and_reposts: true,
        pre_offset: false,
        multiplicative: false,
        cut: 0.75,
        followed_factors: None,
        other_factors: None,
    }
}

macro_rules! scorer {
    ($name:ident, $krate:ident $(, $switch:ident)?) => {
        /// Weighted scores followed by final scores.
        fn $name(s: &Settings, posts: &[Post]) -> Vec<f64> {
            use $krate::{inputs::*, phoenix_scores::PhoenixScores, scoring, weights::ValueModelWeights};
            let weights = ValueModelWeights {
                favorite: 0.708,
                reply: 5.0,
                report: -234.0,
                cont_dwell_time: 0.0075,
                enable_author_diversity: s.diversity,
                author_diversity_decay: s.decay,
                author_diversity_floor: s.floor,
                oon_rescore_in_network_replies_retweets: s.cut_replies_and_reposts,
                multiplier_pre_offset: s.pre_offset,
                multiplicative: s.multiplicative,
                $($switch: s.switch,)?
                ..Default::default()
            };
            let factors = |f: Option<(f64, f64)>| f.and_then(|(a, b)| ClassFactors::new(a, b));
            let context = QueryScoringContext {
                effective_oon_weight: s.cut,
                oon_factors: factors(s.other_factors),
                in_network_factors: factors(s.followed_factors),
            };
            let candidates: Vec<_> = posts
                .iter()
                .map(|p| CandidateScoringInputs {
                    phoenix_scores: PhoenixScores {
                        favorite_score: p.favorite,
                        reply_score: p.reply_score,
                        report_score: p.report,
                        dwell_time: p.dwell,
                        ..Default::default()
                    },
                    author_id: p.author,
                    in_network: p.followed,
                    is_reply: p.reply,
                    is_retweet: p.repost,
                    weighted_score: p.start,
                    author_exploration_bonus: p.bonus,
                    cold_start_lift_to_rank: p.lift,
                    ..Default::default()
                })
                .collect();
            let out = scoring::compute_value_scores(&weights, &context, &candidates);
            out.weighted.into_iter().chain(out.scores).collect()
        }
    };
}
scorer!(published, published);
scorer!(changed, changed, author_diversity_exempt_best_post);
scorer!(proven, proven);

fn finals(mut all: Vec<f64>) -> Vec<f64> {
    all.split_off(all.len() / 2)
}

fn bits(all: &[f64]) -> Vec<u64> {
    // Rust leaves the sign and payload of NaN unspecified, so treat every NaN alike.
    all.iter()
        .map(|x| if x.is_nan() { u64::MAX } else { x.to_bits() })
        .collect()
}

fn ranking(scores: &[f64]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..scores.len()).collect();
    order.sort_by(|&i, &j| scores[j].total_cmp(&scores[i]));
    order
}

/// Any settings and any inputs, including combinations X does not use today.
fn wild(r: &mut Random, switch: bool, odd_scores: bool) -> (Settings, Vec<Post>) {
    let factors = |r: &mut Random| (r.below(4) == 0).then(|| (r.unit() * 1.5, r.unit() * 1.5));
    let settings = Settings {
        switch,
        diversity: r.below(8) != 0,
        decay: r.pick(&[0.5, 0.5, 0.8, 0.0, 1.0]),
        floor: r.pick(&[0.25, 0.25, 0.0, 0.6]),
        cut_replies_and_reposts: r.below(6) != 0,
        pre_offset: r.below(8) == 0,
        multiplicative: r.below(10) == 0,
        cut: r.pick(&[0.75, 0.75, 0.5, 0.00001, 1.0]),
        followed_factors: factors(r),
        other_factors: factors(r),
    };
    let (posts, authors, cached) = (1 + r.below(12), 1 + r.below(5), r.below(2) == 0);
    let feed = (0..posts)
        .map(|_| {
            let usual = match r.below(4) {
                0 => r.below(16) as f64 / 2.0,
                1 => r.below(3) as f64 * 0.0004,
                _ => r.unit() * 3.0,
            };
            let odd = odd_scores && r.below(12) == 0;
            let start = if odd {
                r.pick(&[f64::NAN, f64::INFINITY, 0.0, -0.0])
            } else {
                usual
            };
            Post {
                author: r.below(authors),
                followed: r.pick(&[Some(true), Some(true), Some(false), None]),
                reply: r.below(2) == 0,
                repost: r.below(5) == 0,
                start: cached.then_some(start),
                favorite: Some(r.unit()),
                reply_score: Some(r.unit() * 0.3),
                report: (r.below(4) == 0).then(|| r.unit() * 0.02),
                dwell: (r.below(2) == 0).then(|| r.unit() * 60.0),
                bonus: if r.below(6) == 0 { r.unit() * 0.3 } else { 0.0 },
                lift: (r.below(20) == 0).then(|| r.below(12) as u32),
            }
        })
        .collect();
    (settings, feed)
}

/// Improve one post in each random feed. Scores are multiples of 1/256, so every
/// product and sum below is exact and comparisons need no tolerance.
fn improve_one(label: &str, seed: u64, adjust: impl Fn(&mut Settings)) {
    let (mut off, mut on) = (defaults(false), defaults(true));
    adjust(&mut off);
    adjust(&mut on);
    let mut r = Random(seed);
    let (mut falls_x, mut falls_ours, mut kept) = (0u64, 0u64, 1.0f64);
    let (mut feeds_changed, mut most_moved) = (0u64, 0usize);
    let (mut cutoffs, mut fewer_authors, mut lower_total) = (0u64, 0u64, 0u64);
    for _ in 0..FEEDS {
        let followed: Vec<bool> = (0..4).map(|_| r.below(4) != 0).collect();
        let before: Vec<Post> = (0..2 + r.below(9))
            .map(|_| {
                let (author, kind) = (r.below(4), r.below(4));
                Post {
                    author,
                    followed: Some(followed[author as usize]),
                    reply: kind == 0,
                    repost: kind == 1,
                    start: Some(r.below(4096) as f64 / 256.0),
                    ..Default::default()
                }
            })
            .collect();
        let pick = r.below(before.len() as u64) as usize;
        let mut after = before.clone();
        after[pick].start = before[pick]
            .start
            .map(|s| s + (1 + r.below(2048)) as f64 / 256.0);
        let best = |scores: &[f64]| {
            let own = scores
                .iter()
                .zip(&before)
                .filter(|(_, p)| p.author == before[pick].author);
            own.map(|(s, _)| *s).fold(0.0, f64::max)
        };

        let (x, ours) = (
            finals(published(&off, &before)),
            finals(changed(&on, &before)),
        );
        let (old, new) = (best(&x), best(&finals(published(&off, &after))));
        if new < old {
            falls_x += 1;
            kept = kept.min(new / old);
        }
        falls_ours += u64::from(best(&finals(changed(&on, &after))) < best(&ours));

        feeds_changed += u64::from(x != ours);
        for author in 0..4 {
            let moved = (0..x.len()).filter(|&i| before[i].author == author && x[i] != ours[i]);
            most_moved = most_moved.max(moved.count());
        }
        let (rank_x, rank_ours) = (ranking(&x), ranking(&ours));
        let (mut total_x, mut total_ours) = (0.0, 0.0);
        let (mut seen_x, mut seen_ours) = ([false; 4], [false; 4]);
        for k in 0..x.len() {
            total_x += x[rank_x[k]];
            total_ours += ours[rank_ours[k]];
            seen_x[before[rank_x[k]].author as usize] = true;
            seen_ours[before[rank_ours[k]].author as usize] = true;
            let count = |seen: [bool; 4]| seen.iter().filter(|s| **s).count();
            cutoffs += 1;
            fewer_authors += u64::from(count(seen_ours) < count(seen_x));
            lower_total += u64::from(total_ours < total_x);
        }
    }
    assert_eq!((falls_ours, fewer_authors, lower_total), (0, 0, 0));
    println!("{label}. {FEEDS} feeds, one post improved in each.");
    println!(
        "  X lowered that author's best score {falls_x} times. Largest loss {:.2}%.",
        100.0 * (1.0 - kept)
    );
    println!("  With the switch on it fell {falls_ours} times.");
    println!(
        "  The switch changed {feeds_changed} feeds and at most {most_moved} posts per author."
    );
    println!(
        "  Of {cutoffs} cutoffs, {fewer_authors} had fewer authors and {lower_total} a lower total score."
    );
}

// Force the failure geometry: the promotion is exactly one binary64
// step and the rival ties the old secondary score. Include every finite
// exponent, both sides of each boundary, subnormals and both post types.
fn close_scores() {
    let mut count = 0;
    let mut r = Random(0x93d2168bc);
    let block = 1u64 << 52;
    for exponent in 0..2047u64 {
        for j in 0..50 {
            let frac = match j {
                0 => 0,
                1 => 1,
                2 => block - 1,
                3 => block - 2,
                _ => r.below(block),
            };
            let start = f64::from_bits(exponent * block + frac);
            let old = start * 0.75;
            let high = f64::from_bits(old.to_bits() + 1);
            let low = high * 0.625;
            if high > start || low == 0.0 || low >= old {
                continue;
            }
            let mut feed = [Post::default(), Post::default(), Post::default()];
            for (p, value) in feed.iter_mut().zip([start, low, high]) {
                p.followed = Some(true);
                p.start = Some(value);
            }
            feed[0].reply = j % 2 == 0;
            feed[0].repost = !feed[0].reply;
            feed[1].author = 1;
            let x = finals(published(&defaults(false), &feed));
            let ours = finals(changed(&defaults(true), &feed));
            assert_eq!(x, [old, low, low]);
            assert_eq!(ours[2], high);
            assert_eq!(ours[1], low);
            assert!(ours[0] < low);
            assert_eq!(ranking(&ours), [2, 1, 0]);
            assert!(high - old >= low - ours[0]);
            count += 1;
        }
    }
    println!("Passed {count} one-step promotions with an exact tie for second place.");
}

fn main() {
    let post = |author, start, reply, repost| Post {
        author,
        start: Some(start),
        reply,
        repost,
        followed: Some(true),
        ..Default::default()
    };
    println!(
        "Three tweets. Final scores for your reply or repost, your original and Ada's original."
    );
    let topic = |switch| Settings {
        cut: 0.5,
        ..defaults(switch)
    };
    for (label, start, repost, cut) in [
        ("Reply at 7.875", 7.875, false, 0.75),
        ("Reply at 8", 8.0, false, 0.75),
        ("Repost at 7.875", 7.875, true, 0.75),
        ("Repost at 8", 8.0, true, 0.75),
        ("Reply at 8 in a topic feed", 8.0, false, 0.5),
    ] {
        let feed = [
            post(0, start, !repost, repost),
            post(0, 8.0, false, false),
            post(1, 7.0, false, false),
        ];
        let settings = |switch| {
            if cut == 0.5 {
                topic(switch)
            } else {
                defaults(switch)
            }
        };
        let x = finals(published(&settings(false), &feed));
        println!(
            "  {label}. X {x:?}, switch on {:?}",
            finals(changed(&settings(true), &feed))
        );
    }
    let five = [
        post(2, 30.0, true, false),
        post(2, 34.0, false, false),
        post(2, 38.0, true, false),
        post(1, 19.0, false, false),
        post(0, 33.0, true, false),
    ];
    let order = |scores: Vec<f64>| -> String {
        ranking(&scores)
            .iter()
            .map(|&i| char::from(b'A' + five[i].author as u8))
            .collect()
    };
    println!(
        "Five tweets. X ranks {}, switch on {}.",
        order(finals(published(&defaults(false), &five))),
        order(finals(changed(&defaults(true), &five)))
    );
    let kept = [
        post(0, 10.0, false, false),
        post(0, 9.0, true, false),
        post(1, 5.0, false, false),
    ];
    let mut no_cut = defaults(false);
    no_cut.cut_replies_and_reposts = false;
    println!(
        "Your original, your reply and Ada's original. X {:?}, reply and repost cut off {:?}, switch on {:?}",
        finals(published(&defaults(false), &kept)),
        finals(published(&no_cut, &kept)),
        finals(changed(&defaults(true), &kept))
    );

    // Rerun the two counterexamples against all three implementations.
    let tied = [
        post(0, 1.2, true, false),
        post(1, 0.5625, false, false),
        post(0, 0.9, false, false),
    ];
    let close = [
        post(0, 0.19, true, false),
        post(0, 0.14250000000000004, false, false),
    ];
    let original = |posts: &[Post]| finals(published(&defaults(false), posts));
    let prototype = |posts: &[Post]| finals(proven(&defaults(true), posts));
    let guarded = |posts: &[Post]| finals(changed(&defaults(true), posts));
    let authors = |scores: &[f64]| {
        ranking(scores)
            .iter()
            .map(|&i| tied[i].author)
            .collect::<Vec<_>>()
    };
    let ranks = [
        authors(&original(&tied)),
        authors(&prototype(&tied)),
        authors(&guarded(&tied)),
    ];
    assert_eq!(ranks, [vec![0, 1, 0], vec![0, 0, 1], vec![0, 1, 0]]);
    let totals =
        [original(&close), prototype(&close), guarded(&close)].map(|s| s.iter().sum::<f64>());
    assert!(totals[0] > totals[1] && totals[0] <= totals[2]);
    println!(
        "Rounding regressions, X / prototype / guarded. Authors {ranks:?}, totals {totals:?}."
    );

    close_scores();
    let (mut r, mut posts, mut different) = (Random(0x9E3779B97F4A7C15), 0, 0u64);
    for _ in 0..FEEDS {
        let (settings, feed) = wild(&mut r, false, true);
        posts += feed.len();
        different +=
            u64::from(bits(&published(&settings, &feed)) != bits(&changed(&settings, &feed)));
    }
    assert_eq!(different, 0);
    println!("Switch off, any settings, NaN and infinity included. {FEEDS} feeds, {posts} posts.");
    println!("  {different} feeds differ from X's scorer (all NaNs treated as equal).");

    let (mut fired, mut different) = (0u64, 0u64);
    for _ in 0..FEEDS {
        let (settings, feed) = wild(&mut r, true, false);
        let ours = bits(&changed(&settings, &feed));
        fired += u64::from(ours != bits(&published(&settings, &feed)));
        different += u64::from(ours != bits(&proven(&settings, &feed)));
    }
    println!("Switch on, any settings, finite scores. {FEEDS} feeds, {fired} changed.");
    println!(
        "  {different} feeds differ from the unguarded prototype (all NaNs treated as equal)."
    );

    improve_one("Main For You feed", 1, |_| {});
    improve_one("Topic feed", 2, |s| s.cut = 0.5);
    improve_one(
        "Main feed without the cut on followed accounts' replies and reposts",
        3,
        |s| s.cut_replies_and_reposts = false,
    );
}

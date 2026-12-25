// Appended to a temporary copy of Asher Feldman's differential test by
// scripts/upstream.sh. All original tests and both sets of unit tests run.
mod revised {
    include!("../../../vendor/fixed/xai-value-model/scoring.rs");
}

mod reply_paradox {
    use super::*;
    use inputs::{CandidateScoringInputs as Post, QueryScoringContext as Context};

    fn ctx() -> Context {
        Context {
            effective_oon_weight: 0.75,
            ..Default::default()
        }
    }

    fn post(id: u64, reply: bool, base: f64) -> Post {
        Post {
            author_id: id,
            in_network: Some(true),
            is_reply: reply,
            weighted_score: Some(base),
            ..Default::default()
        }
    }

    fn trio(r: f64) -> [Post; 3] {
        [post(1, true, r), post(1, false, 8.0), post(2, false, 7.0)]
    }

    fn both(posts: &[Post]) -> (Vec<f64>, Vec<f64>) {
        let w = default_weights();
        let context = ctx();
        let old = scoring::compute_value_scores(&w, &context, posts);
        let new = revised::compute_value_scores(&w, &context, posts);
        let generic = g::compute_value_scores(
            &to_generic_weights(&w),
            &g::QueryScoringContext {
                effective_oon_weight: 0.75,
                oon_factors: None,
                in_network_factors: None,
            },
            &posts.iter().map(to_generic_candidate).collect::<Vec<_>>(),
        );
        let bits = |xs: &[f64]| xs.iter().map(|x| x.to_bits()).collect::<Vec<_>>();
        assert_eq!(bits(&old.weighted), bits(&generic.weighted));
        assert_eq!(bits(&old.scores), bits(&generic.scores));
        assert_eq!(bits(&old.weighted), bits(&new.weighted));
        (old.scores, new.scores)
    }

    #[test]
    fn game_both_orders() {
        for (i, j, expected, fixed) in [
            (0, 1, [6.75, 5.0], [4.21875, 8.0]),
            (1, 2, [8.0, 7.0], [8.0, 7.0]),
            (2, 0, [7.0, 6.75], [7.0, 6.75]),
        ] {
            let cards = trio(9.);
            for reverse in [false, true] {
                let mut pair = [cards[i].clone(), cards[j].clone()];
                if reverse {
                    pair.reverse();
                }
                let (mut old, mut new) = both(&pair);
                if reverse {
                    old.reverse();
                    new.reverse();
                }
                assert_eq!(old, expected);
                assert_eq!(new, fixed);
                if !reverse {
                    eprintln!("pair {i}{j}: {old:?} -> {new:?}");
                }
            }
        }
    }

    #[test]
    fn first_to_101_and_back() {
        for k in [1, 100] {
            for r in [7.9, 8.1] {
                let mut posts = vec![post(1, true, r), post(1, false, 8.)];
                posts.extend((0..k).map(|id| post(2 + id, false, 7.)));
                let (old, new) = both(&posts);
                let rank = |xs: &[f64]| rank_of(xs, 0).min(rank_of(xs, 1));
                assert_eq!(rank(&old), if r < 8. { 1 } else { k as usize + 1 });
                assert_eq!(rank(&new), 1);
                assert_eq!(new[1], 8.);
                assert_eq!(old[2..], new[2..]);
                eprintln!(
                    "{k} rivals, reply {r}: best rank {} -> {}. Author {:?} -> {:?}",
                    rank(&old),
                    rank(&new),
                    &old[..2],
                    &new[..2]
                );
            }
        }
    }

    #[test]
    fn exact_tie_and_adjacent_floats() {
        let (old, new) = both(&trio(7.875));
        assert_eq!(old, [3.69140625, 8., 7.]);
        assert_eq!(old, new);
        let before = f64::from_bits(8.0_f64.to_bits() - 1);
        let after = f64::from_bits(8.0_f64.to_bits() + 1);
        for swap in [false, true] {
            for r in [before, 8., after] {
                let mut cards = trio(r);
                if swap {
                    cards.swap(0, 1);
                }
                let (mut old, mut new) = both(&cards);
                if swap {
                    old.swap(0, 1);
                    new.swap(0, 1);
                }
                let loses = r > 8. || (r == 8. && !swap);
                assert_eq!(old[1], if loses { 5. } else { 8. });
                assert_eq!(new[1], 8.);
                if !swap {
                    eprintln!(
                        "r={r:?} first={:?} revised={:?}",
                        old[0].max(old[1]),
                        new[0].max(new[1])
                    );
                }
            }
        }
    }

    #[test]
    fn from_predictions_without_cached_scores() {
        for p in [0.079, 0.081, 0.09] {
            let mut cards = trio(0.);
            for (post, prob) in cards.iter_mut().zip([p, 0.08, 0.07]) {
                post.weighted_score = None;
                post.phoenix_scores.reply_score = Some(prob);
            }
            let (old, new) = both(&cards);
            assert_eq!(old[2], new[2]);
            assert_eq!(old[0].max(old[1]) > old[2], p < 0.08);
            assert!(new[1] > new[2] && new[1] > new[0]);
            eprintln!("predicted reply {p}: {old:?} -> {new:?}");
        }
    }

    #[test]
    fn one_author_schedule_exhaustive_grid() {
        // Four posts, three candidate kinds, five nonnegative scores.
        let mut checked = 0;
        for mut code in 0..15_u32.pow(4) {
            let cards: Vec<_> = (0..4)
                .map(|_| {
                    let digit = (code % 15) as usize;
                    code /= 15;
                    let mut item = post(1, digit / 5 == 1, [0., 6., 7., 8., 9.][digit % 5]);
                    item.is_retweet = digit / 5 == 2;
                    item
                })
                .collect();
            let solo = |p: &Post| {
                p.weighted_score.unwrap() * if p.is_reply || p.is_retweet { 0.75 } else { 1. }
            };
            let mut indices = [0, 1, 2, 3];
            indices.sort_by(|&i, &j| solo(&cards[j]).total_cmp(&solo(&cards[i])));
            let (old, fixed) = both(&cards);
            for (k, i) in indices.into_iter().enumerate() {
                assert_eq!(fixed[i], solo(&cards[i]) * [1., 0.625, 0.4375, 0.34375][k]);
            }
            let max = |xs: &[f64]| xs.iter().copied().fold(0., f64::max);
            assert!(max(&old) <= max(&fixed));
            assert_eq!(max(&fixed), solo(&cards[indices[0]]));
            checked += 1;
        }
        assert_eq!(checked, 50625);
        eprintln!("{checked} four-post batches checked");
    }

    #[test]
    fn unmodified_branches_preserve_scores() {
        for pre in [true, false] {
            let mut w = default_weights();
            w.multiplier_pre_offset = pre;
            w.enable_author_diversity = pre;
            let cs = trio(8.1);
            let old = scoring::compute_value_scores(&w, &ctx(), &cs);
            let new = revised::compute_value_scores(&w, &ctx(), &cs);
            assert_eq!(old.scores, new.scores);
        }
    }

    #[test]
    fn classes_use_their_own_standalone_scores() {
        let w = default_weights();
        let cs = trio(8.1);
        for factors in [(1., 1.), (1.25, 0.6)] {
            let mut context = ctx();
            context.in_network_factors = inputs::ClassFactors::new(factors.0, factors.1);
            let fixed = revised::compute_value_scores(&w, &context, &cs);
            let one = |i| revised::compute_value_scores(&w, &context, &cs[i..=i]).scores[0];
            assert_eq!(fixed.scores[0].max(fixed.scores[1]), one(0).max(one(1)));
            assert_eq!(fixed.scores[2], one(2));
            if factors.0 == 1. {
                // X retains two different floating-point multiplication orders.
                // Check the precise outputs of both paths for this input.
                let plain = revised::compute_value_scores(&w, &ctx(), &cs).scores;
                assert_eq!(plain[0], (8.1 * 0.625) * 0.75);
                assert_eq!(fixed.scores[0], (8.1 * 0.75) * 0.625);
                assert_eq!(fixed.scores[0].to_bits().abs_diff(plain[0].to_bits()), 1);
                assert_eq!(fixed.scores[1..], plain[1..]);
            }
        }
    }
    #[test]
    fn one_step_hundred_places() {
        let below = f64::from_bits(0.08_f64.to_bits() - 1);
        for p in [below, 0.08, 0.079, 0.081] {
            let mut cards = vec![post(1, true, 0.), post(1, false, 0.)];
            cards.extend((2..102).map(|id| post(id, false, 0.)));
            for (i, c) in cards.iter_mut().enumerate() {
                c.weighted_score = None;
                c.phoenix_scores.reply_score = Some(match i {
                    0 => p,
                    1 => 0.08,
                    _ => 0.07,
                });
            }
            let (old, new) = both(&cards);
            let best = |xs: &[f64]| rank_of(xs, 0).min(rank_of(xs, 1));
            assert_eq!(best(&old), if p < 0.08 { 1 } else { 101 });
            assert_eq!(best(&new), 1);
            assert_eq!(old[2..], new[2..]);
            eprintln!(
                "p={p:?} best rank {} -> {}. Author {:?} -> {:?}",
                best(&old),
                best(&new),
                &old[..2],
                &new[..2]
            );
        }
    }

    #[test]
    fn paired_vectors() {
        use std::io::Write;
        let mut output = std::env::var_os("REPLY_VECTORS")
            .map(|path| std::io::BufWriter::new(std::fs::File::create(path).unwrap()));
        let mut changed = 0;
        for seed in 0..512_u64 {
            let cards: Vec<_> = (0..(seed % 13))
                .map(|j| {
                    let t = (seed + 1) * 7919 + 104729 * j + 37 * j * seed;
                    let mut c = post((t / 11) % 3, t % 3 == 1, ((t / 5) % 20) as f64 / 10.);
                    c.is_retweet = t % 3 == 2;
                    if seed % 5 == 1 {
                        c.in_network = Some(false);
                    }
                    if seed % 7 == 3 {
                        c.weighted_score = None;
                        c.phoenix_scores.reply_score = Some(((t / 19) % 90) as f64 / 100.);
                    }
                    c
                })
                .collect();
            let (old, new) = both(&cards);
            if old != new {
                changed += 1;
            }
            if let Some(writer) = &mut output {
                let line = old
                    .iter()
                    .chain(&new)
                    .map(|s| s.to_bits().to_string())
                    .collect::<Vec<_>>()
                    .join(",");
                writeln!(writer, "{seed}|{line}").unwrap();
            }
        }
        assert!(changed > 0);
        if let Some(w) = &mut output {
            w.flush().unwrap();
        }
        eprintln!("{changed} of 512 deterministic probes distinguish the two policies");
    }

    #[test]
    fn unchanged_penalties_can_reduce_top_two_author_count() {
        let cs = [
            post(1, false, 10.0),
            post(1, true, 9.0),
            post(1, false, 8.0),
            post(2, false, 4.5),
        ];
        let (old, new) = both(&cs);
        assert_eq!(old, [10., 4.21875, 3.5, 4.5]);
        assert_eq!(new, [10., 2.953125, 5., 4.5]);
        assert_eq!(rank_of(&old, 3), 2);
        assert_eq!(rank_of(&new, 3), 3);
    }
}

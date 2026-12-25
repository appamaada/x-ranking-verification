#![allow(dead_code)]
// The Lean side enumerates all feasible representative lists. Here we
// check the efficient implementation and its deferred eligibility adapter.
mod choice;
mod deferred;
use choice::{Tweet, select};
use deferred::{Verdict, select_deferred, select_two_batches};
fn fmt(xs: &[Tweet]) -> String {
    xs.iter()
        .map(|x| x.id.to_string())
        .collect::<Vec<_>>()
        .join(",")
}
fn main() {
    for seed in 0..4096_u64 {
        let code = |i: u64| (seed + 1) * 7919 + 104729 * i + 37 * i * seed + 11 * i * i;
        let mut items: Vec<_> = (0..seed % 7)
            .map(|i| Tweet {
                id: i,
                author: (code(i) / 17) % (seed % 5 + 1),
                thread: (code(i) / 23) % ((seed / 5) % 5 + 1),
                score: ((code(i) / 11) % 7) as f64 / 8.,
            })
            .collect();
        if seed % 2 != 0 {
            items.reverse();
        }
        let limit = ((seed / 7) % 7) as usize;
        let all = select(&items, limit);
        let check = |xs: &[u64]| {
            Ok::<_, ()>(
                xs.iter()
                    .map(|&i| {
                        (
                            i,
                            if (code(i) / 29) % 4 != 0 {
                                Verdict::Allow
                            } else {
                                Verdict::Deny
                            },
                        )
                    })
                    .collect(),
            )
        };
        let page = select_deferred(&items, limit, check).unwrap();
        let capped = select_two_batches(&items, limit, check).unwrap();
        assert_eq!(fmt(&page.tweets), fmt(&capped.tweets));
        assert!(capped.cost.batches <= 2);
        println!("{}|{}|{}", seed, fmt(&all), fmt(&page.tweets));
    }
}

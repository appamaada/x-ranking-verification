mod choice;
mod best_pair;
use choice::{Tweet, select};
fn main() {
    for mut n in 0..6561_u64 {
        let s: [u64; 4] = std::array::from_fn(|_| {
            let digit = n % 9;
            n /= 9;
            digit
        });
        let tweets: [Tweet; 4] = std::array::from_fn(|i| Tweet {
            id: i as u64,
            author: (i / 2) as u64,
            thread: (i % 2) as u64,
            score: s[i] as f64,
        });
        let baseline = select(&tweets, 2);
        let [a, b] = best_pair::best_pair(s);
        println!("{}{} {a}{b}", baseline[0].id, baseline[1].id);
    }
}

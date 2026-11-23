use core::str::FromStr;

pub struct Token;

impl FromStr for Token {
    type Err = ();

    fn from_str(_: &str) -> Result<Self, Self::Err> {
        Ok(Token)
    }
}

pub trait Convert {
    fn convert(self);
}

impl<T> Convert for T {
    fn convert(self) {}
}

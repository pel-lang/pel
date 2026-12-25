#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Manner {
    Plain,
    Acting,
    Weaving,
    Calm,
}

impl Manner {
    pub(super) fn lift(self) -> Option<&'static str> {
        match self {
            Self::Plain => None,
            Self::Acting => Some("acts_lift"),
            Self::Weaving => Some("weaves_code"),
            Self::Calm => Some("calms_lift"),
        }
    }

    pub(super) fn follow(self) -> &'static str {
        match self {
            Self::Plain => "follow",
            Self::Acting => "acts_follow",
            Self::Weaving => "follow_w",
            Self::Calm => "calms_follow",
        }
    }

    pub(super) fn leave(self) -> &'static str {
        match self {
            Self::Plain => "leave",
            Self::Acting => "acts_leave",
            Self::Weaving => "leave_w",
            Self::Calm => "calms_leave",
        }
    }

    pub(super) fn fueled(self) -> bool {
        match self {
            Self::Plain => false,
            Self::Acting => true,
            Self::Weaving => false,
            Self::Calm => false,
        }
    }

    pub(super) fn turns(self) -> &'static str {
        match self {
            Self::Plain => "",
            Self::Acting => "intro1; ",
            Self::Weaving => "intro1; intro1; intro1; ",
            Self::Calm => "intro1; ",
        }
    }

    pub(super) fn trap(self) -> &'static str {
        match self {
            Self::Plain => "",
            Self::Acting => " \"Y\"",
            Self::Weaving => " \"act\" \"J\" \"Q\"",
            Self::Calm => " \"Z\"",
        }
    }

    pub(super) fn lead(self) -> &'static str {
        match self {
            Self::Plain => "",
            Self::Acting => "Y ",
            Self::Weaving => "act J Q ",
            Self::Calm => "Z ",
        }
    }

    pub(super) fn names(self) -> &'static [(&'static str, &'static str)] {
        match self {
            Self::Plain => &[],
            Self::Acting => &[("Y", "num -> bool")],
            Self::Weaving => &[
                ("act", "num -> act"),
                ("J", "pool -> (num -> bool) -> (num -> num) -> bool"),
                ("Q", "num"),
            ],
            Self::Calm => &[("Z", "num -> bool")],
        }
    }

    pub(super) fn first(self) -> &'static str {
        match self {
            Self::Plain => "",
            Self::Acting => "\"Y\" ",
            Self::Weaving => "\"act\" \"J\" \"Q\" ",
            Self::Calm => "\"Z\" ",
        }
    }
}

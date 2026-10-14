pub mod dummy_fns;
pub mod ssa_preprocess;

use rustc_ast::{
    token::{CommentKind, Delimiter, Lit, Token, TokenKind},
    tokenstream::{DelimSpan, Spacing, TokenStream, TokenTree},
    *,
};
use rustc_span::{DUMMY_SP, Ident, symbol::Symbol};
use thin_vec::ThinVec;

/// Empty `#[doc]` on the struct.
/// cc https://github.com/Artisan-Lab/RAPx/issues/184
fn doc_attr() -> Attribute {
    Attribute {
        kind: AttrKind::DocComment(CommentKind::Line, Symbol::intern("doc")),
        id: AttrId::ZERO,
        style: AttrStyle::Outer,
        span: DUMMY_SP,
    }
}

// #[stable(feature = "foo", since = "1.93")]
fn stability_attr() -> Attribute {
    let mut attr = NormalAttr::from_ident(Ident::from_str("stable"));
    let tokens: Vec<_> = {
        let feature = Token::from_ast_ident(Ident::from_str("feature"));
        let eq = Token::new(TokenKind::Eq, DUMMY_SP);
        let feature_val = Token::new(
            TokenKind::Literal(Lit::new(token::LitKind::Str, Symbol::intern("foo"), None)),
            DUMMY_SP,
        );
        let comma = Token::new(TokenKind::Comma, DUMMY_SP);
        let since = Token::from_ast_ident(Ident::from_str("since"));
        let since_val = Token::new(
            TokenKind::Literal(Lit::new(token::LitKind::Str, Symbol::intern("1.93"), None)),
            DUMMY_SP,
        );
        [feature, eq, feature_val, comma, since, eq, since_val]
            .into_iter()
            .map(|t| TokenTree::Token(t, Spacing::Alone))
            .collect()
    };
    let delim_args = DelimArgs {
        dspan: DelimSpan::dummy(),
        delim: Delimiter::Parenthesis,
        tokens: TokenStream::new(tokens),
    };
    #[cfg(rapx_has_attr_item_kind)]
    {
        attr.item.args = rustc_ast::AttrItemKind::Unparsed(AttrArgs::Delimited(delim_args));
    }
    #[cfg(not(rapx_has_attr_item_kind))]
    {
        attr.item.args = AttrArgs::Delimited(delim_args);
    }
    Attribute {
        kind: AttrKind::Normal(attr.into()),
        id: AttrId::ZERO,
        style: AttrStyle::Outer,
        span: DUMMY_SP,
    }
}

// #[allow(missing_debug_implementations)]
//
// The injected items are analysis scaffolding, not part of the crate's real
// API; they must never trip the user crate's own deny-level lints (e.g.
// tokio-sync's `#![deny(missing_debug_implementations)]` fails the build on
// the injected `SSAstmt`/`ESSAstmt` structs).
fn allow_attr(lint_name: &str) -> Attribute {
    let mut attr = NormalAttr::from_ident(Ident::from_str("allow"));
    let tokens = vec![TokenTree::Token(
        Token::from_ast_ident(Ident::from_str(lint_name)),
        Spacing::Alone,
    )];
    let delim_args = DelimArgs {
        dspan: DelimSpan::dummy(),
        delim: Delimiter::Parenthesis,
        tokens: TokenStream::new(tokens),
    };
    #[cfg(rapx_has_attr_item_kind)]
    {
        attr.item.args = rustc_ast::AttrItemKind::Unparsed(AttrArgs::Delimited(delim_args));
    }
    #[cfg(not(rapx_has_attr_item_kind))]
    {
        attr.item.args = AttrArgs::Delimited(delim_args);
    }
    Attribute {
        kind: AttrKind::Normal(attr.into()),
        id: AttrId::ZERO,
        style: AttrStyle::Outer,
        span: DUMMY_SP,
    }
}

fn set_attrs(build_std: bool) -> ThinVec<Attribute> {
    let mut v = ThinVec::with_capacity(3);
    v.push(doc_attr());
    v.push(allow_attr("missing_debug_implementations"));
    if build_std {
        v.push(stability_attr());
    }
    v
}

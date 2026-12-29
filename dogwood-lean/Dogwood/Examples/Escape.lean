import Dogwood.Frontend.Escape
import Dogwood.Frontend.Augment.TypeText

/-!
# Examples: Dogwood's escaping

Each line is what Rust 1.100.1 prints (`str::escape_debug`, `char::escape_debug`, `{:?}`), and
so what both frontends print, checked by evaluation.
-/

namespace Dogwood.Examples.Escape

open Dogwood.Frontend.Escape

-- A grapheme extender (U+0301, combining acute accent) is escaped wherever it is in a string.
#guard strEscapeDebug "á" = "a\\u{301}"
#guard strEscapeDebug "́a" = "\\u{301}a"
#guard charEscapeDebug '́' = "\\u{301}"
#guard strDebug "á" = "\"a\\u{301}\""
-- An unassigned code point of plane 11 is not printable.
#guard strEscapeDebug (String.singleton (Char.ofNat 0xb2cb2) ++ "Deb") = "\\u{b2cb2}Deb"
-- Letters and pictographs beyond ASCII are printable, U+0558 too (Unicode 18 assigns it).
#guard strEscapeDebug "é😀" = "é😀"
#guard strEscapeDebug "\u0558" = "\u0558"
-- Format characters (soft hyphen, zero-width space, BOM, a tag) are not; nor C1 controls.
#guard strEscapeDebug "­" = "\\u{ad}"
#guard strEscapeDebug "it's ​\"" = "it\\'s \\u{200b}\\\""
#guard strDebug "it's ​\"" = "\"it's \\u{200b}\\\"\""
#guard strEscapeDebug "﻿x" = "\\u{feff}x"
#guard strEscapeDebug (String.singleton (Char.ofNat 0xe0001)) = "\\u{e0001}"
#guard strEscapeDebug "\u007f\u0085 " = "\\u{7f}\\u{85}\\u{a0}"
#guard charEscapeDebug '‍' = "\\u{200d}"
#guard charEscapeDebug '\'' = "\\'"

-- The schema text of a provider field's type decodes these escapes, as Cedar's parser does.
#guard Dogwood.Frontend.Augment.TypeText.unescape "\\u{1}a\\u{301}\\'\\u{zz}".toList =
  "\u0001a\u0301'u{zz}".toList

end Dogwood.Examples.Escape

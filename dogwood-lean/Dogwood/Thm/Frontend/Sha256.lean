import Dogwood.Frontend.Identity.Sha256

/-!
# The linear-time SHA-256 is SHA-256

`Dogwood.Frontend.Sha256` defines SHA-256 twice: the reference definitions (`word`, `schedule`,
`digest`, `hex`), which read the message's bytes through `ByteArray.data`, and the ones the
frontend runs (`wordFast`, `scheduleFast`, `digestFast`, `hexFast`), which read them in place.
Each fast definition is equal to its reference counterpart, as a function (`hexFast_eq_hex`).
-/

namespace Dogwood.Thm.Frontend.Sha256

open Dogwood.Frontend.Sha256

/-- Reading a byte in place is reading it through `ByteArray.data`. -/
theorem byteAt_eq (b : ByteArray) (j : Nat) : byteAt b j = b.data.getD j 0 := by
  cases b
  rfl

/-- The big-endian word at a byte offset is the same read in place as through `ByteArray.data`. -/
theorem wordFast_eq_word : wordFast = word := by
  funext b i
  simp only [wordFast, word, byteAt_eq]

/-- The message schedule of a block is the same with either word read. -/
theorem scheduleFast_eq_schedule : scheduleFast = schedule := by
  funext b off
  simp only [scheduleFast, schedule, wordFast_eq_word]

/-- The digest of a message is the same with either schedule. -/
theorem digestFast_eq_digest : digestFast = digest := by
  funext msg
  simp only [digestFast, digest, scheduleFast_eq_schedule]

/-- The linear-time hexadecimal SHA-256 that the frontend computes is the reference `hex`, so the
version hash, the rule revisions and the leaf content hashes are unchanged by computing them
with `hexFast`. -/
theorem hexFast_eq_hex : hexFast = hex := by
  funext s
  simp only [hexFast, hex, digestFast_eq_digest]

end Dogwood.Thm.Frontend.Sha256

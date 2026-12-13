module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, ⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, ⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, ⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (63 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (127 : ActiveMask 3) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (187 : ActiveMask 3) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (223 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (254 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (255 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (495 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (495 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (511 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (511 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (127 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (127 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (247 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (255 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (695 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (703 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (763 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (767 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (923 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (923 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (927 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (927 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (957 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (959 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (1751 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (1759 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (1759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (1789 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (1789 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (1791 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (1791 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1885 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1887 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1917 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1919 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (2014 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (2015 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (2046 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (2047 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-3166419) 33554432, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (20, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (20, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (27, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (30, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2783309) 33554432, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (16, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (17, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (25, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (27, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (25, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (27, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (33, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-3529287) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (19, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (20, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (25, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (27, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (26, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (30, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (33, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3529287) 67108864, #[(⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (19, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (20, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (25, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (27, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (26, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (30, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (33, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (68599) 8388608, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (36, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (40, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (45, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (45, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (64, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (57, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (61, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (78, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (73, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (78, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1168491) 33554432, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (40, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (48, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (59, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (61, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (78, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-3949109) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (42, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (45, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (62, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (80, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3949109) 67108864, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (42, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (45, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (62, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (80, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1966971) 33554432, #[(⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (55, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (57, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (59, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (61, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (71, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (71, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (73, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (76, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (78, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (80, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (82, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (156063) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (37, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (41, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (46, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (53, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (65, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (60, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (73, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (74, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (79, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-4795645) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (39, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (41, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (50, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (60, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (75, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (77, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (79, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-4986605) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (43, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (46, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (63, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (65, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (75, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (81, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-925049) 8388608, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (44, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (47, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (50, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (63, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (65, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (74, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (77, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (79, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-496617) 16777216, #[(⟨5, 63, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (54, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (56, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (58, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (60, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (70, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (75, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (72, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (74, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (77, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (79, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (83, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1928241) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (15, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (28, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (24, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (29, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (32, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (35, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1847301) 67108864, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (21, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (28, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (29, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (31, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (35, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, ⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, ⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (63 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (127 : ActiveMask 3) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (187 : ActiveMask 3) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (223 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (254 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (255 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, ⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (495 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (495 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (511 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (511 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (127 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (127 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (247 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (255 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (695 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (703 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (763 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (767 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (923 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (923 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (927 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (927 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (957 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (959 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (1751 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (1759 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (1759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (1789 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (1789 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (1791 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (1791 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1885 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1887 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1917 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1919 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (2014 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (2015 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (2046 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (2047 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1313465) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (17, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (21, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (22, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (31, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (29, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (35, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (36, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (39, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1496121) 33554432, #[(⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (20, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (27, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (28, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (34, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (29, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (35, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (36, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (39, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-814555) 33554432, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (41, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (45, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (51, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (54, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (62, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (73, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (65, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (69, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (83, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (86, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (97, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (518307) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (43, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (45, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (58, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (62, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (67, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (69, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (87, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (90, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (505173) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (47, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (51, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (71, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (73, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (79, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (83, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (87, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (95, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (97, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (375381) 16777216, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (50, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (54, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (58, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (62, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (71, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (73, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (82, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (86, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (90, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (95, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (97, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (654521) 16777216, #[(⟨5, 63, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (63, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (65, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (67, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (69, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (79, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (83, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (87, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (82, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (86, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (90, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (95, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (97, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-17726011) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (15, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (26, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (24, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (33, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (38, ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩), (40, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (4267193) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (23, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (25, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (33, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (37, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (40, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-7635841) 16777216, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (19, ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩), (25, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (24, ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩), (33, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (30, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (37, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (38, ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩), (40, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (1514557) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (18, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (23, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (26, ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (30, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (37, ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩), (38, ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩), (40, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1952459) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (42, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (46, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (52, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (53, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (61, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (74, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (70, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (84, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (85, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (93, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-106053) 4194304, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (44, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (46, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (57, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (61, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (70, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (88, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (93, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (100, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-592061) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (48, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (52, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (72, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (74, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (84, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (88, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (96, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (100, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (834683) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (49, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (53, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (57, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (61, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (72, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (74, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (85, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (93, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (96, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (100, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (1703571) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (64, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (66, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (68, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (70, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (80, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (84, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (88, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (85, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (93, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (96, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (100, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, ⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, ⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (63 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (127 : ActiveMask 3) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (187 : ActiveMask 3) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (223 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (254 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (255 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (495 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (495 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (511 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (511 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (127 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (127 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (247 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (255 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (695 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (703 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (763 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (767 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (923 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (923 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (927 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (927 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (957 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (959 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (1751 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (1759 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (1759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (1789 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (1789 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (1791 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (1791 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1885 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1887 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1917 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1919 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (2014 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (2015 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (2046 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (2047 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-986553) 33554432, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (29, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (35, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (69, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (64, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (81, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (91, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (104, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1468055) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (34, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (35, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (61, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (64, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (86, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (86, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (91, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (104, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2191831) 33554432, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (38, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (67, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (69, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (86, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (96, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (104, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-2191831) 33554432, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (38, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (67, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (69, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (86, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (96, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (104, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-2117719) 67108864, #[(⟨5, 63, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (56, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (58, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (61, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (64, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (86, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (78, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (86, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (91, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (96, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (98, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (101, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (104, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-3005003) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (30, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (36, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (70, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (59, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (65, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (82, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (93, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (105, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-9083761) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (33, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (36, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (48, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (62, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (65, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (87, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (88, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (93, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (105, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-855077) 33554432, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (39, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (68, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (70, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (79, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (82, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (87, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (97, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (105, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-17281883) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (40, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (43, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (48, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (68, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (70, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (88, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (93, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (97, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (105, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (836805) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (57, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (59, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (62, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (65, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (79, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (82, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (87, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (92, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (80, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (88, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (93, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (97, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (99, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (102, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (105, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2726189) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (15, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (21, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (22, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (25, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (27, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1297827) 33554432, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (19, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (20, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (25, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (26, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-2536507) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (17, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (19, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (21, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (26, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (27, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-4802853) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (18, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (20, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (22, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (25, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (23, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (26, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (27, ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩), (28, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-313537) 16777216, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (31, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (37, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (45, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (71, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (66, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (84, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (94, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (85, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (95, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (100, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (106, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-862339) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (32, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (37, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (50, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (63, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (66, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (89, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (94, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (90, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (95, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (103, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (106, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00672
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, ⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, ⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (63 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (126 : ActiveMask 3) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (127 : ActiveMask 3) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (187 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (223 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (254 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (255 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (495 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (495 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (511 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (511 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (127 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (127 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (247 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (254 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (254 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (255 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (510 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (510 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (695 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (703 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (703 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (763 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (767 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (923 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (923 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (927 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (927 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (954 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (954 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (957 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (958 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (959 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1022 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1022 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1751 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1759 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (1789 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (1789 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (1791 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (1791 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (1885 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (1887 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (1887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : canonicalTargetsOK (1917 : ActiveMask 4) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : canonicalTargetsOK (1919 : ActiveMask 4) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : canonicalTargetsOK (2012 : ActiveMask 4) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, canonicalTargetsOK_sound (2012 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : canonicalTargetsOK (2014 : ActiveMask 4) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : canonicalTargetsOK (2015 : ActiveMask 4) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : canonicalTargetsOK (2046 : ActiveMask 4) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, canonicalTargetsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : canonicalTargetsOK (2047 : ActiveMask 4) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, canonicalTargetsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : canonicalTargetsOK (4060 : ActiveMask 4) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, canonicalTargetsOK_sound (4060 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : canonicalTargetsOK (4061 : ActiveMask 4) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, canonicalTargetsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : canonicalTargetsOK (4063 : ActiveMask 4) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, canonicalTargetsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK41⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34, targetPart35, targetPart36, targetPart37, targetPart38, targetPart39, targetPart40, targetPart41]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (643917) 33554432, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (30, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (39, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (58, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (60, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (69, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (72, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (75, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (90, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (92, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (189699) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (32, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (35, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (38, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (58, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (60, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (71, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (74, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (77, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (90, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (92, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (1852305) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (42, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (44, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (48, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (54, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (69, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (72, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (75, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (71, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (74, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (77, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (84, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (86, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (90, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (92, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-4630793) 67108864, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (10, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (18, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (20, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (18, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (20, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (22, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-851) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (20, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (17, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (20, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (21, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-823735) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (16, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (17, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (18, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (20, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (19, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (21, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (22, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-823735) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (16, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (17, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (18, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (20, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (19, ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩), (21, ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩), (22, ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩), (23, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1388907) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 127, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (28, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (40, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (45, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (55, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (70, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (70, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (76, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (93, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (507529) 33554432, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (25, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (28, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (40, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (55, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (73, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (76, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (91, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (93, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (1136293) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (31, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (59, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (67, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (70, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (91, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (93, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (1136293) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (31, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (59, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (67, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (70, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (91, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (93, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-5632827) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (43, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (45, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (49, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (55, ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩), (67, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (70, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (76, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (67, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (73, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (76, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (85, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (87, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (91, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (93, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (5540173) 67108864, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (29, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (50, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (57, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (80, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (88, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (57, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (80, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (88, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (95, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (97, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2383593648022951432313555828675384707) 12144133315005644969679264602004652032, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (27, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (29, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (52, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (53, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (57, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (82, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (88, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (53, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (57, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (82, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (88, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (83, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (96, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (97, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (477086217214305265805032417989236551) 12144133315005644969679264602004652032, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (50, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (82, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (88, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (80, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (82, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (88, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (94, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (95, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (96, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (97, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-287937) 4194304, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (47, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (57, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (82, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (88, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (79, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (83, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (94, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (95, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (96, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (97, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows00688
end

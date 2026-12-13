module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, ⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, ⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, ⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, ⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, ⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (31 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (59 : ActiveMask 3) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (63 : ActiveMask 3) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (185 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (187 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (191 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (207 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩]

theorem keysOK8 : canonicalTargetsOK (221 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (223 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (254 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (255 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (123 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (123 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (247 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (691 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (691 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (694 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (694 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (695 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (701 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (759 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (761 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (763 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (1749 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (1751 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (1781 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1783 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1783 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1881 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1883 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1915 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (1916 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (1917 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (1919 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-410227) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (18, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (25, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (32, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (35, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (42, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (48, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (53, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-792597) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (25, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (27, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (35, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (38, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (48, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (50, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (586423) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (21, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (27, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (32, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (35, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (44, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (50, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (53, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-101525) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (29, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (38, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (42, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (48, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (44, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (50, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (53, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (3903511) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (33, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (37, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (46, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (47, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (54, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (100311) 2097152, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (17, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (23, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (30, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (33, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (41, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (47, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (54, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (116369) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (16, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (22, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (30, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (33, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (40, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (46, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (54, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-5368535) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (28, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (37, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (40, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (46, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (41, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (47, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (54, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-3340791) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (57, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (67, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (65, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (69, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (77, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-4364929) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(17, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (58, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (64, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (67, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (68, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (82, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowWitnessOK targets pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-360075) 4194304, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (64, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (67, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (77, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (1481135) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (65, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (68, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (82, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-28585) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (62, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (69, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (66, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (73, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (77, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (80, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (82, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowWitnessOK targets pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-562823) 33554432, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (26, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (34, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (36, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (45, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (49, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (55, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-2256907) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (19, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (31, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (34, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (39, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (45, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (52, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (55, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2770503) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (20, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (26, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (31, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (34, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (43, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (49, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (52, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (55, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowWitnessOK targets pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows00448
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00464

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 7, 0, 0, #[0, 1, 2]⟩, ⟨3, 7, 0, 0, #[0, 2, 1]⟩, ⟨3, 7, 0, 0, #[1, 1, 1]⟩]

theorem keysOK0 : canonicalTargetsOK (7 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, ⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, ⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, ⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, ⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, ⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (31 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (59 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (63 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (185 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (187 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, ⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (191 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩]

theorem keysOK10 : canonicalTargetsOK (207 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (221 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (223 : ActiveMask 3) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (254 : ActiveMask 3) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (255 : ActiveMask 3) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (123 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (123 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (247 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (691 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (691 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (694 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (694 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (695 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (701 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (759 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (761 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (763 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1749 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1751 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1781 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1783 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1783 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (1881 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (1883 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (1915 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (1916 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : canonicalTargetsOK (1917 : ActiveMask 4) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : canonicalTargetsOK (1919 : ActiveMask 4) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK33⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (2189601) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (30, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (37, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (40, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (46, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (41, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (48, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (52, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (55, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-178329) 67108864, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(22, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (57, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (67, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (65, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (69, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (77, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (1479089) 67108864, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(21, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (58, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (64, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (67, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (68, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (82, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-2697807) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(20, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (60, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (64, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (67, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (77, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (1736383) 16777216, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(19, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (61, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (65, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (68, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (70, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (82, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (2412501) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (62, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (69, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (66, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (73, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (77, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (80, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (81, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (82, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (83, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-447331) 16777216, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (5, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (11, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (13, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (14, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1270765) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (10, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (12, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (13, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (14, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2633757) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (11, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (12, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (14, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-850171) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (25, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (29, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (33, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (35, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (44, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (50, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (53, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-405629) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (28, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (29, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (35, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (38, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (49, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (50, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-473491) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (23, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (28, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (33, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (35, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (42, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (49, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (53, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3059563) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (31, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (38, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (42, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (49, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (44, ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩), (50, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (53, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (56, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-441875) 16777216, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (26, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (27, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (36, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (45, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (47, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (54, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowWitnessOK targets pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-880619) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (24, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (27, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (32, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (43, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (47, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (54, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (297797) 16777216, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (17, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (26, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (32, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (34, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (39, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (45, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (51, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (54, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 7, 0, 1, #[0, 1, 2]⟩]

theorem keysOK0 : canonicalTargetsOK (7 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, ⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, ⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, ⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (31 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (59 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (63 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (185 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (187 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (191 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩]

theorem keysOK10 : canonicalTargetsOK (207 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (221 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (223 : ActiveMask 3) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (254 : ActiveMask 3) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (255 : ActiveMask 3) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (123 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (123 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (247 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (691 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (691 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (694 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (694 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (695 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (701 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (759 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (761 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (763 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1749 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1751 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1781 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1783 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1783 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (1881 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (1883 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (1915 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (1916 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : canonicalTargetsOK (1917 : ActiveMask 4) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : canonicalTargetsOK (1919 : ActiveMask 4) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK33⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (301697) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (25, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (28, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (30, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (34, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (33, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (36, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (38, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (40, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2715135) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (42, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (62, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (58, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (68, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (84, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (67, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (82, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (86, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (90, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (98, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (102, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1467471) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (44, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (46, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (56, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (62, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (64, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (68, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (80, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (84, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (61, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (78, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (86, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (93, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (100, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (102, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-641753) 33554432, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (48, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (56, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (62, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (72, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (84, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (82, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (78, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (86, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (96, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (98, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (100, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (102, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-76527) 16777216, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (50, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (58, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (64, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (68, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (72, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (80, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (84, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (90, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (93, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (96, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (98, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (100, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (102, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1355273) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (53, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (67, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (61, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (71, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (74, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (82, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (78, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (86, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (89, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (90, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (93, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (94, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (96, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (98, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (100, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (102, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowWitnessOK targets pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1309631) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (23, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (27, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (29, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (35, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (37, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (41, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-4125309) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (20, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (23, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (26, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (27, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (32, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (37, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (39, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (41, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-778217) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (11, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (22, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (26, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (27, ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩), (31, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (35, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (39, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (41, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-150943) 4194304, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (24, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (29, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (31, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (35, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (32, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (37, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (39, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (41, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-525289) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(21, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (43, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (59, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (69, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (85, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (70, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (83, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (87, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (91, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (95, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (99, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (103, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-3881983) 33554432, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(20, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (45, ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩), (47, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (57, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (65, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (69, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (81, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (85, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (70, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (87, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (92, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (95, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (101, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (103, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowWitnessOK targets pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-478401) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(19, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (49, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (57, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (73, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (81, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (85, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (83, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (87, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (97, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (99, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (101, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (103, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-11884121) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (51, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (59, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (65, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (69, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (73, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (81, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (85, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (88, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (91, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (92, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (95, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (97, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (99, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (101, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (103, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (2327333) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(17, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (52, ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩), (66, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (60, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (70, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (75, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (83, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (79, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (87, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (88, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (91, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (92, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (95, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (97, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (99, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (101, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (103, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowWitnessOK targets pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-153277) 33554432, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (6, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (7, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (8, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 7, 0, 1, #[0, 1, 2]⟩, ⟨3, 7, 0, 1, #[1, 1, 1]⟩]

theorem keysOK0 : canonicalTargetsOK (7 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, ⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, ⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, ⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, ⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, ⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, ⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, ⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (31 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, ⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (59 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (63 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (185 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (187 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (191 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (207 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (221 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (223 : ActiveMask 3) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (254 : ActiveMask 3) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (255 : ActiveMask 3) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (123 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (123 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (247 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (247 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (691 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (691 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (694 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (694 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (695 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (695 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (701 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (759 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (759 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (761 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (763 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (763 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1749 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (1751 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (1751 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (1781 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (1783 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (1783 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (1881 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (1883 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (1915 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (1915 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (1916 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : canonicalTargetsOK (1917 : ActiveMask 4) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : canonicalTargetsOK (1919 : ActiveMask 4) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, canonicalTargetsOK_sound (1919 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK33⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-153277) 33554432, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1], #[0, 2, 1]⟩), (6, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (11, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (12, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (13, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowWitnessOK targets pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-588451) 2097152, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -2), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (11, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (11, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (13, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-730105) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (19, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (23, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (28, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (30, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (37, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (41, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (42, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (44, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-68123) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (30, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (32, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (38, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (41, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (44, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (38159) 524288, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (16, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (22, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (28, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (30, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (34, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (38, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (42, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (44, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowWitnessOK targets pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2288943) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (27, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (32, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (34, ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩), (38, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (37, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (41, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (42, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (44, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (628961) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(19, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (46, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (61, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (61, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (66, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (68, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (73, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (75, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (628961) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(19, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (46, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (61, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (61, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (66, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (68, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (73, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (75, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2894925) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(18, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (50, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (52, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (56, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (63, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (63, ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩), (66, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (64, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (68, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (77, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowWitnessOK targets pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-338641) 16777216, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(17, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (51, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (58, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (61, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (63, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (73, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (73, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (75, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (77, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-338641) 16777216, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(17, ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩), (51, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (58, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (61, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (63, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (73, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (73, ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩), (75, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (77, ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩), (79, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowWitnessOK targets pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-17645233) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (21, ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩), (25, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (29, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (31, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (36, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (40, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (43, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (45, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (3361291) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (25, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (31, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (33, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (39, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (40, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (45, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-19547125) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (20, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (29, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (31, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (35, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (39, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (43, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (45, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (2338553) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (26, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (33, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (35, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (39, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (36, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (40, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (43, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (45, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-8421231) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 123, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(21, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (47, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (53, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (57, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (54, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (60, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (59, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (62, ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩), (67, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (70, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (72, ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩), (74, ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩), (78, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00496
end

module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows00704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (126 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (126 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (254 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (254 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (510 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (510 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (954 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (954 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (958 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1022 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1022 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (2012 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (2012 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (2014 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (2046 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (2046 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (4060 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (4060 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (4061 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (4063 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨126, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-287937) 4194304, #[(⟨5, 126, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (21, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (28, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (34, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (43, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (59, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (48, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (56, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (62, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (69, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (71, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (74, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (78, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (22710315) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (36, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (51, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (29, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (40, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (52, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (65, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (52, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (65, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-37987961705127531605050720047514389) 769798574096995499270493975309451264, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (33, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (36, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (60, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (35, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (40, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (65, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (65, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (79, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (7781923) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (18, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (45, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (52, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (65, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (79, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (7781923) 67108864, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (18, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (25, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (45, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (52, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (65, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (79, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2466404437098093080139438546333345901) 13856374333745918986868891555570122752, #[(⟨5, 126, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (29, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (35, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (40, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (45, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (52, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (65, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (45, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (52, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (61, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (65, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (79, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-346115107746142233155762061906108457) 13856374333745918986868891555570122752, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(7, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (31, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (41, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (53, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-838147) 33554432, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(7, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (31, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (41, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (53, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (819919699906716303970104495730272697) 6928187166872959493434445777785061376, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (19, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (53, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (44, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (53, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (53, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (72, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-367311) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (31, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (31, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (44, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (53, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (58, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (58, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (72, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-367311) 67108864, #[(⟨5, 126, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (31, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (31, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (44, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (53, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (58, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (58, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (72, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (76, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (76, ⟨#[2, 0, 3, 4, 5, 1], #[1, 5, 0, 2, 3, 4]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (771271165800826293324779805911) 5070602400912917605986812821504, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(10, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (17, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (32, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (42, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (68, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (77, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (10207691) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 510, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(10, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (17, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (38, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (32, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (42, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (68, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (77, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (12096054328510274262484491205757) 141976867225561692967630759002112, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(9, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (20, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (54, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (47, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (77, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (77, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (5717493) 67108864, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1022, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(9, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (20, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (54, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (47, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (73, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (77, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (77, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-32136450360114717157016635583043) 141976867225561692967630759002112, #[(⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1022, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2046, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4060, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (32, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (32, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (42, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (47, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (47, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (57, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (55, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (68, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (73, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (77, ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩), (77, ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (127 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (255 : ActiveMask 4) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (511 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (511 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (955 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (955 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (959 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (1023 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (1023 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (2013 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (2013 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (2015 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (2047 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (4061 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (4063 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (4095 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-411247) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(1, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (17, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (37, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (26, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (37, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (49, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (60, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (60, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-411247) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(1, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (11, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (17, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (37, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (26, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (37, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (49, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (60, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (60, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-591941) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (21, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (60, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (44, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (60, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-591941) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (21, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (60, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (44, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (60, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-591941) 67108864, #[(⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (21, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (26, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (44, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (60, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (44, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (49, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (60, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (2149935) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (12, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (18, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (28, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (28, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (39, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (50, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (51, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (62, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-3431) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (13, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (18, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (29, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (30, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (52, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (30, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (39, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (52, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (61, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (53, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (62, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (72, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (670267) 67108864, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (29, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (45, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (52, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (45, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (50, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (52, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (61, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-261487) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (28, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (30, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (45, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (52, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (46, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (51, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (53, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (62, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-261487) 8388608, #[(⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (28, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (30, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (39, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (45, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (52, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (61, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (46, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (51, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (53, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (62, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (658147) 33554432, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (33, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (42, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (54, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (63, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (66, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2149015) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (35, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (58, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (36, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (42, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (58, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (63, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (59, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (66, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (75, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1492137) 33554432, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (31, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (35, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (40, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (47, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (54, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (63, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-2313157) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (25, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (33, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (36, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (47, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (48, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (57, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (59, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (66, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-2313157) 67108864, #[(⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (25, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (33, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (36, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (42, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (47, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (54, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (63, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (48, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (57, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (59, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (66, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (75, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-568061) 33554432, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (34, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (43, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (56, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (65, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (56, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (65, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (74, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (79, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, ⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (31 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK2 : canonicalTargetsOK (63 : ActiveMask 3) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 0, 1]⟩, ⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, ⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (127 : ActiveMask 3) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (127 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (185 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK5 : canonicalTargetsOK (191 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (207 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (221 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (223 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK9 : canonicalTargetsOK (254 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK10 : canonicalTargetsOK (255 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (255 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (255 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (511 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (511 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (955 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (955 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (959 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (959 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (1023 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (1023 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (2013 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (2013 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (2015 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (2015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (2047 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (4061 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (4061 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (4063 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (4063 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (4095 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (4095 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-672263) 16777216, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (23, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (39, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (39, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (41, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (60, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (40, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (44, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (63, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (63, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (74, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-722913) 33554432, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (39, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (48, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (54, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (63, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowWitnessOK targets pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-722913) 33554432, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (26, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (39, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (41, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (53, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (60, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (62, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (48, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (54, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (63, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-8208105) 67108864, #[(⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (29, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (35, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (40, ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩), (44, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (48, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (54, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (61, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (63, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (48, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (54, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (61, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (63, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (74, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (75, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowWitnessOK targets pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-850495) 33554432, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(9, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (24, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (45, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (37, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (45, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (64, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (59, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (67, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-850495) 33554432, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(9, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (24, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (45, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (37, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (45, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (64, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (59, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (67, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (22183) 2097152, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (27, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (42, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (49, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (55, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (55, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (64, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1020263) 67108864, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (30, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (37, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (37, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (45, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (52, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (59, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (59, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (67, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1020263) 67108864, #[(⟨5, 127, 1, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(7, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (30, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (37, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (37, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (45, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (49, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (52, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (59, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (59, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (67, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (69, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (72, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (76, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-521091) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(12, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (43, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (38, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (46, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (57, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (66, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-521091) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 511, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(12, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (43, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (38, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (46, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (57, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (66, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (127961) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(11, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (28, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (127961) 16777216, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(11, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (28, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (34, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[1, 0, 2, 4, 5, 3], #[1, 0, 2, 5, 3, 4]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (50, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-4091339) 33554432, #[(⟨5, 127, 1, 5, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 127, 1, 5, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1023, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2015, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4061, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 4063, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 4095, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (31, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (38, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (38, ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩), (46, ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩), (51, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (57, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (58, ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩), (66, ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩), (51, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (58, ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩), (57, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (66, ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩), (70, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (73, ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-83707) 4194304, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (13, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (15, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (16, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (17, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (16, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (17, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (18, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (19, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2160269) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (3, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (3, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (14, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (15, ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩), (17, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (17, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (19, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows00752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, ⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, ⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, ⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, ⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (31 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (31 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK2 : canonicalTargetsOK (59 : ActiveMask 3) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (59 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK3 : canonicalTargetsOK (63 : ActiveMask 3) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (63 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (185 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK5 : canonicalTargetsOK (187 : ActiveMask 3) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (187 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK6 : canonicalTargetsOK (191 : ActiveMask 3) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (191 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (207 : ActiveMask 3) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (207 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (221 : ActiveMask 3) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK9 : canonicalTargetsOK (223 : ActiveMask 3) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (223 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK10 : canonicalTargetsOK (254 : ActiveMask 3) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (254 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩]

theorem keysOK11 : canonicalTargetsOK (255 : ActiveMask 3) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (255 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (633 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (633 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (663 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (663 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (694 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (694 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (760 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (760 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (761 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (762 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (923 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (923 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (926 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (926 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (1780 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (1780 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (1781 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (1788 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (1788 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (1881 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (1885 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (5873 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (5875 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (5907 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (5907 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : canonicalTargetsOK (5911 : ActiveMask 4) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, canonicalTargetsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : canonicalTargetsOK (5941 : ActiveMask 4) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : canonicalTargetsOK (5943 : ActiveMask 4) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : canonicalTargetsOK (5948 : ActiveMask 4) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, canonicalTargetsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : canonicalTargetsOK (5949 : ActiveMask 4) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : canonicalTargetsOK (5950 : ActiveMask 4) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, canonicalTargetsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : canonicalTargetsOK (5951 : ActiveMask 4) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK34⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27, targetPart28, targetPart29, targetPart30, targetPart31, targetPart32, targetPart33, targetPart34]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-593889) 16777216, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (8, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (11, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (22, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (27, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (30, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (33, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (35, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-593889) 16777216, #[(⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(4, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (8, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (11, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (22, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (24, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (27, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (30, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (33, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (35, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-892653) 16777216, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (36, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (44, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (46, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (54, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (56, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (67, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (68, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (70, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (72, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (70, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (72, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3638729) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (38, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (44, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (48, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (48, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (54, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (62, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (50, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (68, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (60, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (72, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (60, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (72, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (78, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (140501) 8388608, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (40, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (46, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (48, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (56, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (62, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (70, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (60, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (72, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (74, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (78, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (140501) 8388608, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (40, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (46, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (48, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (54, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (52, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (56, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (62, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (64, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (70, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (60, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (72, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (74, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (78, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-5078481) 67108864, #[(⟨5, 185, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (43, ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩), (67, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (50, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (68, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (58, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (70, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (60, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (72, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (58, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (70, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (60, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (72, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (74, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (76, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (78, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (80, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (4493829) 67108864, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(19, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (37, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (45, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (47, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (57, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (66, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (69, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (71, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (73, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (71, ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩), (73, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1202027) 8388608, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (39, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (45, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (49, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (49, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (55, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (51, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (69, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (73, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (61, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (73, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (79, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (71567) 8388608, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(17, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (41, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (47, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (49, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (53, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (57, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (59, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (71, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (73, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (75, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (79, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (71567) 8388608, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(17, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (41, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (47, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (49, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (55, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (53, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (57, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (65, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (59, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (71, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (73, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (75, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (79, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-4124773) 33554432, #[(⟨5, 185, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (42, ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩), (66, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (51, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (69, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (59, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (71, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (73, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (59, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (71, ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩), (61, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (73, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (75, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (77, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (79, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-310227) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (20, ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩), (25, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (26, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (29, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (28, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (31, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (32, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (34, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-487107) 16777216, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (9, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (10, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (23, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (25, ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩), (29, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (31, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (34, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-529029) 16777216, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (6, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (9, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (21, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (26, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (29, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (32, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (34, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2122719) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (7, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (10, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (21, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (23, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (28, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩), (31, ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩), (32, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩), (34, ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00752
end

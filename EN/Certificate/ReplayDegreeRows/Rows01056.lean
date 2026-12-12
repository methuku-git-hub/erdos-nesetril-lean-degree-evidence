module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows01056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (220 : ActiveMask 3) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (220 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩]

theorem keysOK1 : canonicalTargetsOK (221 : ActiveMask 3) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, canonicalTargetsOK_sound (221 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : canonicalTargetsOK (700 : ActiveMask 4) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, canonicalTargetsOK_sound (700 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : canonicalTargetsOK (701 : ActiveMask 4) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, canonicalTargetsOK_sound (701 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (762 : ActiveMask 4) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (956 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (956 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (957 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (957 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (958 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (958 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (1749 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (1749 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (1881 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (1883 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (1883 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (1885 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (1916 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (1916 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (1917 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (1917 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (2014 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (2014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (5941 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (5948 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (5949 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (5950 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (6010 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (6011 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (6014 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (7071 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (7071 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (7100 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (7101 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (7103 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (3346779) 33554432, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (13, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (36, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (22, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (47, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (62, ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (35, ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩), (57, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (62, ⟨#[5, 3, 2, 1, 0, 4], #[4, 3, 2, 1, 5, 0]⟩), (71, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (46, ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩), (74, ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩), (75, ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (3346779) 33554432, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (13, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (36, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (43, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (22, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (47, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (62, ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (35, ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩), (57, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (62, ⟨#[5, 3, 2, 1, 0, 4], #[4, 3, 2, 1, 5, 0]⟩), (71, ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩), (46, ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩), (74, ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩), (75, ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-13319147072889654220321469078566925) 866023395859119936679305722223132672, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (12, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (31, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (22, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (47, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (35, ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩), (57, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (62, ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (23, ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩), (60, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (46, ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩), (74, ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩), (46, ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩), (74, ⟨#[4, 5, 1, 3, 0, 2], #[4, 2, 5, 3, 0, 1]⟩), (75, ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowWitnessOK targets pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨220, (0, 3), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1032115) 67108864, #[(⟨5, 220, 2, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩), (12, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (31, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (22, ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩), (47, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (35, ⟨#[4, 3, 1, 0, 2, 5], #[3, 2, 4, 1, 0, 5]⟩), (57, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (62, ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩), (71, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (23, ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩), (60, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (46, ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩), (74, ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩), (46, ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩), (74, ⟨#[4, 5, 1, 3, 0, 2], #[4, 2, 5, 3, 0, 1]⟩), (75, ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1339239372762452200573451582729) 20282409603651670423947251286016, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(4, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (21, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (44, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (58, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (34, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (61, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (45, ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩), (73, ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩), (59, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (73, ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩), (76, ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1107793) 16777216, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(4, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (10, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (21, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (32, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (44, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (58, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (34, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (61, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (45, ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩), (73, ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩), (59, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (73, ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩), (76, ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (19361) 4194304, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(3, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (11, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (21, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (32, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (58, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (58, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (24, ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩), (45, ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩), (59, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (73, ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩), (49, ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩), (76, ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩), (76, ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (19361) 4194304, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(3, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (11, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (21, ⟨#[1, 3, 0, 4, 2, 5], #[2, 0, 4, 1, 3, 5]⟩), (32, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (44, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (33, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (58, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (58, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (72, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (24, ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩), (45, ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩), (59, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (73, ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩), (49, ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩), (76, ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩), (76, ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨220, (0, 3), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (388307167008012314990028444358859) 3833375415090165710126030493057024, #[(⟨5, 220, 2, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 220, 2, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 956, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (14, ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩), (34, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (34, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (61, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (24, ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩), (45, ⟨#[1, 4, 0, 5, 2, 3], #[2, 0, 4, 5, 1, 3]⟩), (59, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (73, ⟨#[1, 4, 0, 5, 3, 2], #[2, 0, 5, 4, 1, 3]⟩), (24, ⟨#[4, 2, 3, 0, 1, 5], #[3, 4, 1, 2, 0, 5]⟩), (59, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (45, ⟨#[4, 1, 5, 0, 2, 3], #[3, 1, 4, 5, 0, 2]⟩), (73, ⟨#[4, 1, 5, 0, 3, 2], #[3, 1, 5, 4, 0, 2]⟩), (49, ⟨#[4, 5, 1, 2, 0, 3], #[4, 2, 3, 5, 0, 1]⟩), (76, ⟨#[3, 5, 0, 4, 1, 2], #[2, 4, 5, 0, 3, 1]⟩), (76, ⟨#[5, 3, 4, 0, 1, 2], #[3, 4, 5, 1, 2, 0]⟩), (83, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-994897) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(7, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (27, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (50, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (50, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (40, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (66, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (53, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (79, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (68, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (79, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (85, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-994897) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(7, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (27, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (50, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (50, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (40, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (66, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (53, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (79, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (68, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (79, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (85, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-463609) 16777216, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(6, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (18, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (27, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (37, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (50, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (56, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (63, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (48, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (53, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (68, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (79, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (84, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (85, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (85, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-463609) 16777216, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(6, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (18, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (27, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (37, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (50, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (56, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (63, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (77, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (48, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (53, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (68, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (79, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (84, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (85, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (85, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1685919) 67108864, #[(⟨5, 221, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (30, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (40, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (40, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (66, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (48, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (53, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (68, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (79, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (48, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (68, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (53, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (79, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (84, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (85, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (85, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (433505) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(9, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (28, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (38, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (52, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (64, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (41, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (67, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (54, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (80, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (70, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (81, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (86, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (89, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-276479) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (17, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (39, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (29, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (52, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (65, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (78, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (42, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (67, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (69, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (80, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (55, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (81, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (87, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (89, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01056

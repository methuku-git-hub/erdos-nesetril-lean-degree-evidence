module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows00784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨3, 7, 0, 0, #[0, 1, 1]⟩, ⟨3, 7, 0, 0, #[0, 2, 0]⟩, ⟨3, 7, 0, 0, #[1, 1, 0]⟩]

theorem keysOK0 : canonicalTargetsOK (7 : ActiveMask 1) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, canonicalTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, ⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, ⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩]

theorem keysOK4 : canonicalTargetsOK (185 : ActiveMask 3) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, canonicalTargetsOK_sound (185 : ActiveMask 3)
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : canonicalTargetsOK (633 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, canonicalTargetsOK_sound (633 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : canonicalTargetsOK (663 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, canonicalTargetsOK_sound (663 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : canonicalTargetsOK (694 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, canonicalTargetsOK_sound (694 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : canonicalTargetsOK (760 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, canonicalTargetsOK_sound (760 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : canonicalTargetsOK (761 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, canonicalTargetsOK_sound (761 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : canonicalTargetsOK (762 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, canonicalTargetsOK_sound (762 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (923 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (923 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 926, 7, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (926 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (926 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (1780 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (1780 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (1781 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (1781 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (1788 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (1788 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (1881 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (1881 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (1885 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (1885 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (5873 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (5875 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5907, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5907, 0, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : canonicalTargetsOK (5907 : ActiveMask 4) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, canonicalTargetsOK_sound (5907 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : canonicalTargetsOK (5911 : ActiveMask 4) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, canonicalTargetsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : canonicalTargetsOK (5941 : ActiveMask 4) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : canonicalTargetsOK (5943 : ActiveMask 4) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, canonicalTargetsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : canonicalTargetsOK (5948 : ActiveMask 4) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, canonicalTargetsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : canonicalTargetsOK (5949 : ActiveMask 4) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : canonicalTargetsOK (5950 : ActiveMask 4) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, canonicalTargetsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : canonicalTargetsOK (5951 : ActiveMask 4) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, canonicalTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK27⟩

def targetParts : List {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  [targetPart0, targetPart1, targetPart2, targetPart3, targetPart4, targetPart5, targetPart6, targetPart7, targetPart8, targetPart9, targetPart10, targetPart11, targetPart12, targetPart13, targetPart14, targetPart15, targetPart16, targetPart17, targetPart18, targetPart19, targetPart20, targetPart21, targetPart22, targetPart23, targetPart24, targetPart25, targetPart26, targetPart27]

def targets : Array PatternKey := (targetParts.flatMap Subtype.val).toArray

theorem targetsValid : ∀ k ∈ targets.toList, ∃ K, serialize K = k := by
  intro k hk
  simp only [targets, List.toList_toArray, List.mem_flatMap] at hk
  obtain ⟨part, _, hk⟩ := hk
  exact part.property k hk

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-4943049) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (27, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (34, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (41, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (45, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (52, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (76, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (62, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (90, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (92, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-4943049) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (Nat × ReplayPermutation) := [(11, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (27, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (34, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (41, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (48, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (45, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (52, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (63, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (66, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (58, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (76, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (62, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (90, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (92, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-6760589) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (Nat × ReplayPermutation) := [(10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (29, ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩), (69, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (43, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (74, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (58, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (76, ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩), (62, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (81, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (58, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (76, ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩), (62, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (81, ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩), (84, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (86, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (90, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (92, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-2012121) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (Nat × ReplayPermutation) := [(16, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (35, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (37, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (50, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (54, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (70, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (72, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (75, ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩), (79, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (78, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (80, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (93, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-4764083) 67108864, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (Nat × ReplayPermutation) := [(15, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (23, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (32, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (38, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (39, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (50, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (64, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (42, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (72, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (59, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (79, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (60, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (80, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (89, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (93, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (2447865) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (Nat × ReplayPermutation) := [(14, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (25, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (35, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (38, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (49, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (47, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (54, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (55, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (75, ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩), (59, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (79, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (83, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (89, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (93, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-758045) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (Nat × ReplayPermutation) := [(13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (28, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (37, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (39, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (50, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (47, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (54, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (64, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (67, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (57, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (78, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (60, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (80, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (83, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (89, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (93, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowWitnessOK targets pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-57523) 262144, #[(⟨5, 185, 3, 4, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (Nat × ReplayPermutation) := [(12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (30, ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩), (70, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (42, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (72, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (55, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (75, ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩), (59, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (79, ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩), (57, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (78, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (60, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (80, ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩), (83, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (87, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (89, ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩), (93, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowWitnessOK targets pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_witnesses targets targetsValid _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (1854191) 8388608, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (Nat × ReplayPermutation) := [(20, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (22, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (33, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (36, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (36, ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (53, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (71, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (73, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (77, ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (77, ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩), (82, ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (94, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-5503511) 33554432, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (Nat × ReplayPermutation) := [(19, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (24, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (33, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (40, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (40, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (51, ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩), (65, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (44, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (73, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (61, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (82, ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩), (91, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (94, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (10497011) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (26, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (36, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (40, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (53, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (65, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (77, ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (91, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (94, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (10497011) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (Nat × ReplayPermutation) := [(18, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (26, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (36, ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩), (40, ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩), (51, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (46, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (53, ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩), (65, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (68, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (56, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (77, ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (91, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (94, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (14563625) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (Nat × ReplayPermutation) := [(17, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (31, ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩), (71, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (44, ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩), (73, ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩), (56, ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩), (77, ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩), (61, ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩), (82, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (56, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (77, ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩), (61, ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩), (82, ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩), (85, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (88, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (91, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩), (94, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-8362567) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

def witnesses13 : List (Nat × ReplayPermutation) := [(1, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (4, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (8, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-4861317) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

def witnesses14 : List (Nat × ReplayPermutation) := [(2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (3, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (6, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (7, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3084933) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

def witnesses15 : List (Nat × ReplayPermutation) := [(0, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (5, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩), (7, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩), (8, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (9, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows00784

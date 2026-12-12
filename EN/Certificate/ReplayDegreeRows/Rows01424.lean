module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows01424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨2, 1, 0, 0, #[0, 5]⟩, ⟨2, 1, 0, 0, #[1, 4]⟩]

theorem keysOK0 : sharedTargetsOK (1 : ActiveMask 0) keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsOK_sound (1 : ActiveMask 0)
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) _ keysOK0⟩

def keys1 : List PatternKey := [⟨3, 3, 0, 0, #[0, 4, 0]⟩, ⟨3, 3, 0, 0, #[3, 0, 1]⟩, ⟨3, 3, 0, 0, #[3, 1, 0]⟩, ⟨3, 3, 0, 0, #[4, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK (3 : ActiveMask 1) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨3, 7, 0, 0, #[0, 4, 0]⟩]

theorem keysOK2 : sharedTargetsOK (7 : ActiveMask 1) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys7.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, ⟨4, 13, 2, 2, #[3, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, ⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys1023.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK (5887 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK (6143 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK (8191 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK (16383 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK (32767 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_sound (32767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[0, 5]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨2, 1, 0, 0, #[1, 4]⟩, targetPart0.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 4, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[3, 0, 1]⟩, targetPart1.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[3, 1, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[4, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 0, #[0, 4, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[3, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, targetPart8.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 1), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-155755) 67108864, #[(⟨5, 1023, 0, 0, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target14, ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩), (target23, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (target28, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target28, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (target36, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target34, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (target41, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (target41, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (target47, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target34, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target41, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (target41, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (target47, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (target46, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target52, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (target52, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (target54, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1391127) 67108864, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(target17, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target26, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target37, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target29, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (target38, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (target38, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (target48, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target29, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target38, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (target38, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (target48, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (target42, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (target49, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (target49, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (target55, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-208377) 33554432, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target16, ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩), (target21, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (target26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target30, ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩), (target37, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target32, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (target38, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (target43, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (target48, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target32, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (target38, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (target43, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (target48, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (target45, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (target49, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (target53, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (target55, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-208377) 33554432, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-106515) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target15, ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩), (target24, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (target29, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (target32, ⟨#[2, 0, 3, 1, 4, 5], #[1, 3, 0, 2, 4, 5]⟩), (target38, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (target32, ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩), (target38, ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩), (target43, ⟨#[3, 0, 1, 2, 4, 5], #[1, 2, 3, 0, 4, 5]⟩), (target48, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target35, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (target42, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (target45, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (target49, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (target45, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target49, ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩), (target53, ⟨#[4, 0, 1, 2, 3, 5], #[1, 2, 3, 4, 0, 5]⟩), (target55, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-106515) 8388608, #[(⟨5, 1023, 0, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(target19, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (target22, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target27, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target31, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target39, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target31, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (target39, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (target39, ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩), (target50, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target33, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target40, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (target44, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (target51, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (target44, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (target51, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (target51, ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩), (target56, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target19, ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩), (target22, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target27, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target31, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target39, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target31, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (target39, ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩), (target39, ⟨#[2, 3, 1, 0, 4, 5], #[3, 2, 0, 1, 4, 5]⟩), (target50, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target33, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target40, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (target44, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (target51, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (target44, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (target51, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (target51, ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩), (target56, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-94761) 33554432, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1493461) 67108864, #[(⟨5, 1023, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 32767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target18, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target25, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (target33, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target33, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (target40, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (target33, ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩), (target44, ⟨#[0, 3, 1, 4, 2, 5], #[0, 2, 4, 1, 3, 5]⟩), (target44, ⟨#[3, 0, 1, 4, 2, 5], #[1, 2, 4, 0, 3, 5]⟩), (target51, ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩), (target33, ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩), (target44, ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩), (target44, ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩), (target51, ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩), (target40, ⟨#[3, 4, 0, 1, 2, 5], #[2, 3, 4, 0, 1, 5]⟩), (target51, ⟨#[2, 4, 1, 0, 3, 5], #[3, 2, 0, 4, 1, 5]⟩), (target51, ⟨#[4, 2, 1, 0, 3, 5], #[3, 2, 1, 4, 0, 5]⟩), (target56, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1563745) 67108864, #[(⟨2, 1, 0, 0, #[0, 4]⟩, 1), (⟨2, 1, 0, 0, #[0, 5]⟩, -1), (⟨3, 3, 0, 0, #[4, 0, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[0, 1], #[0, 1]⟩), (target5, ⟨#[1, 0, 2], #[1, 0, 2]⟩), (target6, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[0, 4]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3678219) 67108864, #[(⟨2, 1, 0, 0, #[0, 4]⟩, 1), (⟨2, 1, 0, 0, #[1, 4]⟩, -1), (⟨3, 3, 0, 0, #[0, 4, 0]⟩, -1), (⟨3, 7, 0, 0, #[0, 4, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1], #[0, 1]⟩), (target2, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target6, ⟨#[0, 1, 2], #[0, 1, 2]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-813753) 16777216, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[4, 0, 0]⟩, -1), (⟨4, 7, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(target5, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target7, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩), (target10, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target11, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target13, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowDirectOK pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (520649) 67108864, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 1, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 3, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target4, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target8, ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩), (target10, ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩), (target12, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (target13, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[3, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1308921) 33554432, #[(⟨3, 3, 0, 0, #[3, 0, 0]⟩, 1), (⟨3, 3, 0, 0, #[3, 0, 1]⟩, -1), (⟨4, 13, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[3, 0, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨4, 31, 1, 1, #[3, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(target3, ⟨#[0, 1, 2], #[0, 1, 2]⟩), (target9, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target11, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩), (target12, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩), (target13, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows01424

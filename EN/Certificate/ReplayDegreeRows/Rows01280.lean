module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows01280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, ⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys255.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys767.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1919.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK (2047 : ActiveMask 4) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK (5875 : ActiveMask 4) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK (5951 : ActiveMask 4) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK (6007 : ActiveMask 4) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK (6014 : ActiveMask 4) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK (6015 : ActiveMask 4) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK (6143 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK (6655 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK (7103 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK (7167 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK (8157 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK (8159 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK (8191 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-442071) 16777216, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target2, ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩), (target13, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target19, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target30, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target36, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target30, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target36, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target58, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target64, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target46, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target68, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target75, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target81, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target75, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target81, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target90, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target96, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowDirectOK pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-442071) 16777216, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-835315) 33554432, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (target25, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (target30, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target30, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target36, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target51, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target58, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target58, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target64, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target56, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target75, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target75, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target81, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target87, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target90, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target90, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target96, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-835315) 33554432, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1022067) 67108864, #[(⟨5, 255, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target42, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (target46, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target46, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (target68, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target56, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target75, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target75, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target81, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target56, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (target75, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target75, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (target81, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target87, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target90, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target90, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target96, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-7167679) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(target7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target27, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target37, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target31, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target40, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target59, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target65, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target47, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target69, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target72, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target82, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target77, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target85, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target91, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-3456467) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(target6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target17, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (target20, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target33, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target37, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target35, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target40, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target62, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target65, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target49, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (target69, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target78, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target82, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target80, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (target85, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target94, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-3242125) 67108864, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(target5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target23, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (target27, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target33, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target37, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target52, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target59, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target62, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target65, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target54, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target72, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target78, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target82, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target91, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target94, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-96117) 2097152, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target26, ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩), (target31, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target35, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target40, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target52, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target59, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target62, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target65, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target57, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (target77, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target80, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (target85, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target91, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target94, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 2), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2733853) 33554432, #[(⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(target3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target43, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (target47, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target49, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (target69, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target54, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target72, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target78, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target82, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target57, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (target77, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target80, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (target85, ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩), (target88, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target91, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target94, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2958427) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target15, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target28, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target28, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (target38, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target60, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target66, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target48, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target71, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target74, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target84, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target74, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (target84, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target98, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2048571) 33554432, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(target10, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target18, ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩), (target21, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target34, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target34, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target38, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target63, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target66, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target50, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (target71, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target79, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target84, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target79, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (target84, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target95, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target98, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (99913) 8388608, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩), (target24, ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩), (target28, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target34, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target38, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target53, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target60, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target63, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target66, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target55, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target74, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target79, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target84, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target89, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target95, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target98, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (99913) 8388608, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-3964781) 67108864, #[(⟨5, 255, 1, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target44, ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩), (target48, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target50, ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩), (target71, ⟨#[0, 1, 2, 5, 3, 4], #[0, 1, 2, 4, 5, 3]⟩), (target55, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target74, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target79, ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩), (target84, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target55, ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩), (target74, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (target79, ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩), (target84, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target89, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target92, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target95, ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩), (target98, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowDirectOK pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨255, (0, 2), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3897729) 67108864, #[(⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(target12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target22, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target29, ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩), (target39, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target32, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (target41, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target61, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target67, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target45, ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩), (target70, ⟨#[0, 1, 3, 4, 2, 5], #[0, 1, 4, 2, 3, 5]⟩), (target73, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target83, ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩), (target76, ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩), (target86, ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩), (target93, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target99, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowDirectOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows01280

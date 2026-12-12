module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows01072

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, ⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, ⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, ⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys957.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys957_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : canonicalTargetsOK (5941 : ActiveMask 4) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, canonicalTargetsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : canonicalTargetsOK (5949 : ActiveMask 4) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, canonicalTargetsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : canonicalTargetsOK (5950 : ActiveMask 4) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, canonicalTargetsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : canonicalTargetsOK (6010 : ActiveMask 4) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, canonicalTargetsOK_sound (6010 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : canonicalTargetsOK (6011 : ActiveMask 4) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, canonicalTargetsOK_sound (6011 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : canonicalTargetsOK (6014 : ActiveMask 4) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, canonicalTargetsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : canonicalTargetsOK (7100 : ActiveMask 4) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, canonicalTargetsOK_sound (7100 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : canonicalTargetsOK (7101 : ActiveMask 4) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, canonicalTargetsOK_sound (7101 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : canonicalTargetsOK (7103 : ActiveMask 4) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, canonicalTargetsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) _ keysOK19⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, targetPart0.property _ (by decide +kernel)⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, targetPart0.property _ (by decide +kernel)⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart1.property _ (by decide +kernel)⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart2.property _ (by decide +kernel)⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart3.property _ (by decide +kernel)⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart4.property _ (by decide +kernel)⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart5.property _ (by decide +kernel)⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart6.property _ (by decide +kernel)⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart7.property _ (by decide +kernel)⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart8.property _ (by decide +kernel)⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart9.property _ (by decide +kernel)⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, targetPart10.property _ (by decide +kernel)⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart11.property _ (by decide +kernel)⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart12.property _ (by decide +kernel)⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart13.property _ (by decide +kernel)⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart14.property _ (by decide +kernel)⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart15.property _ (by decide +kernel)⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, targetPart16.property _ (by decide +kernel)⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart17.property _ (by decide +kernel)⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, targetPart18.property _ (by decide +kernel)⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, targetPart19.property _ (by decide +kernel)⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (96863) 2097152, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × ReplayPermutation) := [(target2, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target22, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (target29, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target41, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target58, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target72, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target76, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target78, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target55, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (target66, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target89, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target99, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target106, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target110, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target111, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target116, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1354857) 67108864, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × ReplayPermutation) := [(target1, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target19, ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩), (target39, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target30, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (target60, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target72, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target76, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target78, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target94, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target52, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (target90, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target67, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (target100, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target106, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target110, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target111, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target116, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowDirectOK pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1857919) 33554432, #[(⟨5, 221, 0, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × ReplayPermutation) := [(target0, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target36, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (target46, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (target48, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (target84, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target55, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (target66, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target89, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target99, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target52, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (target90, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target67, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (target100, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target106, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target110, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target111, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target116, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowDirectOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (3213343) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × ReplayPermutation) := [(target7, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target14, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target28, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target40, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target61, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target77, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target95, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target45, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (target83, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target65, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target98, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target92, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target102, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target109, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target117, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowDirectOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (14877) 33554432, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × ReplayPermutation) := [(target6, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target15, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (target25, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target42, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target32, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (target61, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target79, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target95, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target47, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (target83, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target88, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target98, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target69, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (target102, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target113, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target117, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowDirectOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-4234691) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × ReplayPermutation) := [(target5, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target21, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (target28, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target42, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target59, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target73, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target77, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target79, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target95, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target54, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (target65, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target88, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target98, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target105, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (target109, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target113, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target117, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowDirectOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-2779463) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × ReplayPermutation) := [(target4, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target23, ⟨#[2, 1, 4, 0, 3, 5], #[3, 1, 0, 4, 2, 5]⟩), (target40, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target32, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (target61, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target73, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target77, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target79, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target95, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target56, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (target92, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target69, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (target102, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target105, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (target109, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target113, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target117, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowDirectOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (0, 4), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-2261777) 67108864, #[(⟨5, 221, 0, 3, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 8, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × ReplayPermutation) := [(target3, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target35, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (target45, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (target47, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (target83, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target54, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (target65, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target88, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target98, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target56, ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩), (target92, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target69, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (target102, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target105, ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩), (target109, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target113, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target117, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowDirectOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (3136629) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × ReplayPermutation) := [(target10, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (target16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target31, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target62, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target43, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target62, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target80, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target96, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target49, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (target85, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target68, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target101, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target91, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target101, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target112, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target118, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowDirectOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (3136629) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × ReplayPermutation) := [(target10, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (target16, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target26, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target31, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target62, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target43, ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩), (target62, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target80, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target96, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target49, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (target85, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target68, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target101, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target91, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target101, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target112, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target118, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowDirectOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-249195) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (target20, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (target31, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target43, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target62, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target74, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target80, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target80, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target96, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target53, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target68, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target91, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target101, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target107, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (target112, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target112, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target118, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowDirectOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-249195) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 0, 12, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × ReplayPermutation) := [(target9, ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩), (target20, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (target31, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target43, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target62, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target74, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target80, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target80, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target96, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target53, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target68, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target91, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target101, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target107, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (target112, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target112, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target118, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowDirectOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (3737025) 67108864, #[(⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 6, 10, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2014, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6010, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × ReplayPermutation) := [(target8, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target37, ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩), (target49, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (target49, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (target85, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target53, ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩), (target68, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target91, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target101, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target53, ⟨#[3, 2, 4, 0, 1, 5], #[3, 4, 1, 0, 2, 5]⟩), (target91, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target68, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (target101, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target107, ⟨#[2, 5, 0, 3, 1, 4], #[2, 4, 0, 3, 5, 1]⟩), (target112, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target112, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target118, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowDirectOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_direct _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-237871) 33554432, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × ReplayPermutation) := [(target13, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target17, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target27, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target33, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target38, ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩), (target64, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target81, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target50, ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩), (target86, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target70, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target103, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target87, ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩), (target104, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target114, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target119, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (522817) 33554432, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × ReplayPermutation) := [(target12, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target18, ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩), (target27, ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩), (target44, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target34, ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩), (target64, ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩), (target82, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target51, ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩), (target86, ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩), (target93, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target103, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target71, ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩), (target104, ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩), (target115, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target119, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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
  replayPatternAt 3 ⟨221, (0, 3), (0, 3), #[0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1676257) 67108864, #[(⟨5, 221, 2, 2, #[0, 0, 0, 0, 0]⟩, 1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × ReplayPermutation) := [(target11, ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩), (target24, ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩), (target33, ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩), (target44, ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩), (target63, ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩), (target75, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target81, ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩), (target82, ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩), (target97, ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩), (target57, ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩), (target70, ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩), (target93, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target103, ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩), (target108, ⟨#[5, 2, 3, 0, 1, 4], #[3, 4, 1, 2, 5, 0]⟩), (target114, ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩), (target115, ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩), (target119, ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩)]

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

end EN.Certificate.ReplayDegreeRows.Rows01072

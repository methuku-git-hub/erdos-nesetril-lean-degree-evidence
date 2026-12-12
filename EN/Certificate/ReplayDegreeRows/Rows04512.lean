module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows04512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[2, 1, 4, 3, 0], #[4, 1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨3, 3, 0, 0, #[0, 1, 1]⟩, ⟨3, 3, 0, 0, #[0, 1, 2]⟩, ⟨3, 3, 0, 0, #[0, 2, 0]⟩, ⟨3, 3, 0, 0, #[0, 2, 1]⟩, ⟨3, 3, 0, 0, #[1, 1, 0]⟩, ⟨3, 3, 0, 0, #[1, 1, 1]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (3 : ActiveMask 1) ReplayCompact.Counts3.actions2 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (3 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions2 ReplayCompact.Counts3.actionsOK2 _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys7.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys7_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, ⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, ⟨4, 13, 2, 2, #[0, 0, 1, 2]⟩, ⟨4, 13, 2, 2, #[0, 0, 2, 1]⟩, ⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, ⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, ⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys13.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys13_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, ⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, ⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys30.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, ⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, ⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩, ⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys29.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys29_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩, ⟨5, 58, 3, 3, #[0, 0, 0, 0, 2]⟩, ⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, ⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, ⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩, ⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys58.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys58_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, ⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys62.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, ⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, ⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, ⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, ⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys220.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys220_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, ⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, ⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, ⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 122, 6, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys122.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys122_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys246.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys659.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys659_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys692.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys692_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys694.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys700.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys700_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys758.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys758_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys760.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys922.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1749_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK28 : keys28.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1880.contains k) = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK28 k hk))⟩

def keys29 : List PatternKey := [⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK29 : keys29.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881.contains k) = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK29 k hk))⟩

def keys30 : List PatternKey := [⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK30 : keys30.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883.contains k) = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1883_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK30 k hk))⟩

def keys31 : List PatternKey := [⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK31 : keys31.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884.contains k) = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK31 k hk))⟩

def keys32 : List PatternKey := [⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK32 : keys32.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK32 k hk))⟩

def keys33 : List PatternKey := [⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK33 : keys33.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887.contains k) = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1887_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK33 k hk))⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨3, 3, 0, 0, #[0, 1, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 1, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨3, 3, 0, 0, #[0, 1, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 2, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨3, 3, 0, 0, #[0, 2, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[0, 2, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨3, 3, 0, 0, #[0, 2, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨3, 3, 0, 0, #[1, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨3, 3, 0, 0, #[1, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨3, 3, 0, 0, #[1, 1, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 0, 1, 2]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨4, 13, 2, 2, #[0, 0, 1, 2]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 0, 2, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨4, 13, 2, 2, #[0, 0, 2, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[7]? = some ⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 0, 0, 0, 2]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨5, 58, 3, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 122, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨6, 122, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (1258231) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target9, maskMove1), (target17, maskMove2), (target21, maskMove3), (target23, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-670729) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 13, 2, 2, #[0, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target13, maskMove5), (target19, maskMove6), (target21, maskMove3), (target23, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-4098063) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove0), (target7, maskMove7), (target17, maskMove2), (target19, maskMove6), (target23, maskMove4)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-207611) 16777216, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove8), (target27, maskMove9), (target40, maskMove10), (target37, maskMove11), (target44, maskMove12), (target45, maskMove13), (target47, maskMove14), (target48, maskMove15), (target50, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-3022607) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 0, 2, 1]⟩, -1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove8), (target31, maskMove17), (target36, maskMove18), (target39, maskMove19), (target43, maskMove20), (target45, maskMove13), (target47, maskMove14), (target48, maskMove15), (target50, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1458871) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove8), (target26, maskMove21), (target34, maskMove22), (target39, maskMove19), (target43, maskMove20), (target37, maskMove11), (target44, maskMove12), (target48, maskMove15), (target50, maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (4389713) 67108864, #[(⟨4, 13, 2, 2, #[0, 0, 1, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove8), (target25, maskMove23), (target34, maskMove22), (target36, maskMove18), (target43, maskMove20), (target40, maskMove10), (target44, maskMove12), (target47, maskMove14), (target50, maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1641083) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 692, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target28, maskMove24), (target55, maskMove25), (target63, maskMove26), (target60, maskMove27), (target65, maskMove28), (target66, maskMove29), (target71, maskMove30), (target69, maskMove31), (target73, maskMove32), (target74, maskMove33), (target75, maskMove34), (target76, maskMove35), (target77, maskMove36), (target78, maskMove37), (target79, maskMove38), (target80, maskMove39), (target81, maskMove40)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (703675) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 122, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target31, maskMove24), (target52, maskMove41), (target53, maskMove42), (target58, maskMove43), (target61, maskMove44), (target62, maskMove45), (target64, maskMove46), (target70, maskMove47), (target72, maskMove48), (target60, maskMove27), (target65, maskMove28), (target69, maskMove31), (target73, maskMove32), (target76, maskMove35), (target77, maskMove36), (target80, maskMove39), (target81, maskMove40)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-40871) 4194304, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 659, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target30, maskMove24), (target54, maskMove49), (target57, maskMove50), (target58, maskMove43), (target61, maskMove44), (target67, maskMove51), (target68, maskMove52), (target70, maskMove47), (target72, maskMove48), (target66, maskMove29), (target71, maskMove30), (target69, maskMove31), (target73, maskMove32), (target78, maskMove37), (target79, maskMove38), (target80, maskMove39), (target81, maskMove40)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2517397) 33554432, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target32, maskMove24), (target51, maskMove53), (target53, maskMove42), (target57, maskMove50), (target61, maskMove44), (target59, maskMove54), (target64, maskMove46), (target68, maskMove52), (target72, maskMove48), (target63, maskMove26), (target65, maskMove28), (target71, maskMove30), (target73, maskMove32), (target75, maskMove34), (target77, maskMove36), (target79, maskMove38), (target81, maskMove40)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-910531) 67108864, #[(⟨5, 58, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 58, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 692, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 760, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target29, maskMove24), (target56, maskMove55), (target59, maskMove54), (target62, maskMove45), (target64, maskMove46), (target67, maskMove51), (target68, maskMove52), (target70, maskMove47), (target72, maskMove48), (target74, maskMove33), (target75, maskMove34), (target76, maskMove35), (target77, maskMove36), (target78, maskMove37), (target79, maskMove38), (target80, maskMove39), (target81, maskMove40)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1650895) 16777216, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target6, maskMove56), (target16, maskMove2), (target18, maskMove57), (target22, maskMove4)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1477135) 67108864, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target8, maskMove1), (target16, maskMove2), (target20, maskMove3), (target22, maskMove4)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-2215083) 33554432, #[(⟨3, 3, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target10, maskMove5), (target18, maskMove57), (target20, maskMove3), (target22, maskMove4)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-64847) 33554432, #[(⟨4, 13, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove8), (target24, maskMove58), (target33, maskMove22), (target38, maskMove59), (target41, maskMove20), (target35, maskMove11), (target42, maskMove12), (target46, maskMove60), (target49, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows04512

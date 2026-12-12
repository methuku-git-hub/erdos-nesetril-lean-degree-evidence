module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09216
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (2942 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (2942 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (2943 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (2943 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (3066 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (3066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (3067 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (3067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (3966 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (3966 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (3967 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (3967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (7091 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (7091 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (7155 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (7155 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (7805 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (7805 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (7807 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (7807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (7862 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (7862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (7863 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (7863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (7870 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (7870 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (7871 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (7871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (7930 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (7930 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (7931 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (7931 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (7932 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (7932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (7933 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (7933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (7935 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (7935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (8126 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (8126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (8127 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (8127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (40567 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (40567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (40574 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (40574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (40575 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (40575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (40698 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (40698 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (40699 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (40699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (40702 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (40702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (40703 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (40703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (42222 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (42222 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (42223 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (42223 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (42238 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (42238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (42239 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (42239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (42486 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (42486 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (42487 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (42487 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (42494 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (42494 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (42495 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (42495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (44415 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (44415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (44538 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (44538 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (44539 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (44539 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (44858 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (44858 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (44862 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (44862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (44863 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (44863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (44924 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (44924 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (44925 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (44925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (48829 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (48829 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (48892 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (48892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (59132 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (59132 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (61116 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (61116 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (61119 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (61119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (61244 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (61244 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (61245 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (61245 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61247, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (61247 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (61247 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (61308 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (61308 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (61309 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (61309 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (61311 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (61311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (61373 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (61373 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 61374, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (61374 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (61374 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (61439 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (61439 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[144]? = some ⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[145]? = some ⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[146]? = some ⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[151]? = some ⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[152]? = some ⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[153]? = some ⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[154]? = some ⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[155]? = some ⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[1]? = some ⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[2]? = some ⟨6, 959, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[3]? = some ⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[4]? = some ⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[5]? = some ⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys959[11]? = some ⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 7807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 40575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 40703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 40703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 42495, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 44415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 44863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 44925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 44927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 48831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[2]? = some ⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 48895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 59071, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[2]? = some ⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 61119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 61119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[2]? = some ⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 61244, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[2]? = some ⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[1]? = some ⟨7, 61247, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[1]? = some ⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[1]? = some ⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[2]? = some ⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[1]? = some ⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[1]? = some ⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[1]? = some ⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 61374, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[1]? = some ⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[2]? = some ⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[1]? = some ⟨7, 61375, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[2]? = some ⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[3]? = some ⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[1]? = some ⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (108281) 8388608, #[(⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7862, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove1), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove17), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (3476531) 67108864, #[(⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 42222, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove34), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove35), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove67), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove69), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove42), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨958, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (306473) 33554432, #[(⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove64), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove72), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove68), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove70), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove17), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove42), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (204057) 67108864, #[(⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2942, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove50), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove78), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove72), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1423395) 67108864, #[(⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3066, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3966, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove58), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove51), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove36), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove60), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove55), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1118297) 67108864, #[(⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7091, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7805, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7930, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove62), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove52), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove65), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove53), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove69), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove70), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove56), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove61), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove57), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-148675) 8388608, #[(⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7870, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8126, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61244, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove0), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove1), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove2), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove3), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove5), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove6), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove66), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove8), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove17), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove18), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove74), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove20), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove21), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove23), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove24), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨958, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (1028253) 33554432, #[(⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove33), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove34), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove78), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove36), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove37), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove69), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove39), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove40), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove41), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove9), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove10), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove75), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove12), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove13), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove14), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove15), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove16), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove42), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove43), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove44), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove45), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove71), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove47), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove48), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove49), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove25), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove26), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove27), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove28), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove29), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove30), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove31), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00958.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (1028253) 33554432, #[(⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44858, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44862, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44924, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59132, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61116, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61308, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61373, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-203807) 8388608, #[(⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 959, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove80), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove81), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove82), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove83), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove84), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove85), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove86), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove87), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove88), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove89), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove90), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove91), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove92), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove93), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove94), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove95), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove96), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove97), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove98), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove99), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove100), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove101), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove102), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove103), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove104), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove105), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove106), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove107), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove108), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove109), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove110), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove111), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove112)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-61193) 2097152, #[(⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 959, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove80), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove113), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove82), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove114), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove84), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove115), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove86), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove116), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove88), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove117), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove90), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove118), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove92), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove119), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove94), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove120), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove96), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove121), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove98), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove122), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove100), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove123), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove102), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove124), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove104), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove125), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove106), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove126), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove108), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove127), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove110), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove112)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-519195) 16777216, #[(⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 959, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7155, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7931, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove80), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove129), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove83), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove114), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove84), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove130), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove87), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove116), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove88), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove131), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove91), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove118), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove92), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove95), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove120), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove96), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove133), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove99), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove122), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove100), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove134), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove103), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove124), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove104), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove135), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove107), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove126), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove108), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove136), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove111), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove112)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1881603) 67108864, #[(⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 959, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove80), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove137), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove85), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove115), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove86), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove130), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove87), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove116), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove88), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove138), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove93), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove119), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove94), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove95), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove120), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove96), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove139), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove101), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove123), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove102), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove134), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove103), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove124), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove104), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove140), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove109), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove127), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove110), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove136), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove111), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove112)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨959, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1714435) 67108864, #[(⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove141), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove142), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove89), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove117), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove90), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove131), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove91), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove118), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove92), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove138), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove93), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove119), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove94), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove95), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove120), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove96), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove143), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove105), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove125), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove106), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove135), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove107), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove126), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove108), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove140), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove109), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove127), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove110), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove136), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove111), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove128), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove112)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-1714435) 67108864, #[(⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48829, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61309, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61374, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨959, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-968875) 67108864, #[(⟨6, 959, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 959, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2943, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3967, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7871, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59071, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61119, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61439, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove80), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove81), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove82), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove83), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove84), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove85), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove86), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove87), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove88), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove89), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove90), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove91), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove92), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove144), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove94), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove95), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove96), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove97), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove98), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove99), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove100), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove145), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove102), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove103), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove104), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove105), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove106), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove107), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove108), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove109), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove110), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove111), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows09216.maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00959.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows09312

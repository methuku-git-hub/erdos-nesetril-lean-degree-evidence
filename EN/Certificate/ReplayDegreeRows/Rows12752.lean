module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12672
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows12752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (6909 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (6909 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (6911 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7095 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7158 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7158 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7159 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7933 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7933 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (7934 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (7934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (7935 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (7935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (15799 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (15799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (15863 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (15863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (15869 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (15869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (15871 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (15871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (43879 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (43879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (44007 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (44007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (44010 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (44010 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44283 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44283 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (44287 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44407 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44413 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44413 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44475 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (44478 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (44534 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (44534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (44535 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (44535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (44540 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (44541 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44542 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44542 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44925 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44925 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44926 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (48631 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (48631 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48637 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48637 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48639 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48757 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48757 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (48822 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (48822 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (48827 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (48827 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 48890, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (48890 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (48890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (48891 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (48891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (61117 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (61117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (111982 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (111982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (111991 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (111991 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (111998 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (111998 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (112122 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (112122 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (112123 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (112123 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (114040 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (114040 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (114041 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (114041 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (114046 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (114046 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (114169 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (114169 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (114170 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (114170 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (114174 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (114174 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (120443 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (120443 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 120445, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (120445 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (120445 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 120569, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120569, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (120569 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (120569 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120570, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (120570 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (120570 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (120571 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (120571 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (120574 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (120574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122617, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (122617 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (122617 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (122619 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (122619 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122623, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (122623 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (122623 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 122682, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (122682 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (122682 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 122683, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (122683 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (122683 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (122686 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (122686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (122687 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (122687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 122746, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (122748 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (122748 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 122749, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (122749 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (122749 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : sharedTargetsOK_seven (122879 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, sharedTargetsOK_seven_sound (122879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[302]? = some ⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[303]? = some ⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[304]? = some ⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[309]? = some ⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[310]? = some ⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[311]? = some ⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[312]? = some ⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[313]? = some ⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[314]? = some ⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[1]? = some ⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[2]? = some ⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[3]? = some ⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[4]? = some ⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[5]? = some ⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[6]? = some ⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[11]? = some ⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 15871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 15871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 48767, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 48890, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 48895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 111999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[3]? = some ⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 112127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 114047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[2]? = some ⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[2]? = some ⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[3]? = some ⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 114175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[2]? = some ⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 120445, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 120447, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 120569, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 120569, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 120569, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 120570, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 120570, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 120571, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[2]? = some ⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[3]? = some ⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[1]? = some ⟨7, 120574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[1]? = some ⟨7, 120575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[2]? = some ⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 122617, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[1]? = some ⟨7, 122617, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[1]? = some ⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[2]? = some ⟨7, 122619, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 122623, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[1]? = some ⟨7, 122623, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 122682, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[1]? = some ⟨7, 122682, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 122683, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[1]? = some ⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[1]? = some ⟨7, 122687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 122746, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[1]? = some ⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target201 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[1]? = some ⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target202 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target203 : VerifiedReplayKey :=
  ⟨⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[1]? = some ⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target204 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 122749, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target205 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[1]? = some ⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target206 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target207 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[1]? = some ⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target208 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[2]? = some ⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target209 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[3]? = some ⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target210 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[0]? = some ⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target211 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[1]? = some ⟨7, 122751, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target212 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[2]? = some ⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target213 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[3]? = some ⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target214 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[4]? = some ⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target215 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[0]? = some ⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target216 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[0]? = some ⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target217 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[1]? = some ⟨7, 122879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1111369) 33554432, #[(⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove49), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove74), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove5), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove6), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove36), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove7), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove8), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove51), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove52), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove13), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove14), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove39), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove15), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove16), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove66), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove75), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove21), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove43), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove44), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove23), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove24), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove67), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove56), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove29), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove47), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1804649) 67108864, #[(⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove57), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove58), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove9), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove77), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove37), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove38), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove11), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove12), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove51), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove52), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove13), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove14), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove39), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove40), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove15), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove16), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove59), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove60), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove25), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove26), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove45), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove46), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove27), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove28), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove67), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove56), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove29), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove47), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1214067) 33554432, #[(⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove61), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove62), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove17), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove18), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove41), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove42), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove19), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove20), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove66), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove75), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove21), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove43), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove44), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove23), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove24), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove59), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove60), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove25), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove26), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove45), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove46), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove27), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove28), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove67), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove56), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove29), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target202, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove47), (target204, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target208, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target213, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1326847) 67108864, #[(⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove63), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove2), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove34), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove4), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove50), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove6), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove36), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove8), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove58), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove77), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove38), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove12), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove52), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove79), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove40), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove16), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove62), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove18), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove42), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove20), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove54), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove22), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove44), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove24), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove60), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove26), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove46), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove28), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove56), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-24045) 2097152, #[(⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7933, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove2), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove3), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove5), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove6), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove7), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove8), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove9), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove77), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove11), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove12), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove13), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove79), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove15), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove16), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove17), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove18), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove19), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove20), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove21), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove22), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove24), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove25), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove26), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove27), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove28), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove29), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1315083) 67108864, #[(⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7158, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7934, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15799, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15869, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove33), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove34), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove3), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove4), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove35), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove36), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove7), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove8), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove37), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove38), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove11), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove12), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove39), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove40), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove15), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove16), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove41), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove42), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove19), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove20), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove43), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove44), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove24), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove45), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove46), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove27), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove28), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove47), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1283253) 67108864, #[(⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44283, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove49), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove50), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove5), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove6), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove35), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove36), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove7), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove8), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove51), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove52), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove13), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove79), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove39), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove40), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove15), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove16), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove53), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove54), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove21), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove22), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove43), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove44), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove24), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove67), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove56), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove29), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove47), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-442133) 67108864, #[(⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44010, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111991, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61117, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114041, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove57), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove58), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove9), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove77), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove37), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove38), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove11), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove12), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove51), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove52), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove13), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove79), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove39), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove40), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove15), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove16), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove59), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove60), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove25), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove26), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove45), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove46), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove27), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove28), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove67), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove56), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove29), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove47), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1917, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1994265) 67108864, #[(⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44926, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111982, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111998, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114046, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112122, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114174, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120569, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120570, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122617, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122683, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122748, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove0), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove61), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove62), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove17), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove18), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove41), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove42), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove19), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove20), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove53), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove54), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove21), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove22), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove43), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove44), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove23), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove24), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove59), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove60), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove25), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove26), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove45), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove46), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove27), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove28), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove67), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove56), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove29), (target201, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove30), (target203, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove47), (target205, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove48), (target209, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove31), (target214, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01917.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-389249) 16777216, #[(⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove80), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove81), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove82), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove83), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove84), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove85), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove86), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove87), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove88), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove89), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove90), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove91), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove92), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove93), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove94), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove95), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove96), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove97), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove98), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove99), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove100), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove101), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove102), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove103), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove104), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove105), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove106), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove107), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove108), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove109), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove110), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove111), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove112)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1041485) 67108864, #[(⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove80), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove113), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove82), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove114), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove84), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove115), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove86), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove116), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove88), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove117), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove90), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove118), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove92), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove119), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove94), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove96), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove121), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove98), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove122), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove100), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove123), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove102), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove124), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove104), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove125), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove106), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove126), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove108), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove127), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove110), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove128), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove112)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-150037) 8388608, #[(⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7159, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15871, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove80), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove129), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove83), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove114), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove84), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove130), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove87), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove116), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove88), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove131), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove91), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove118), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove92), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove132), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove95), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove96), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove133), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove99), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove122), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove100), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove134), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove103), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove124), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove104), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove135), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove107), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove126), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove108), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove136), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove111), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove128), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove112)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-322723) 16777216, #[(⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove80), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove137), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove85), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove115), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove86), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove130), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove87), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove116), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove88), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove138), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove93), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove119), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove94), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove132), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove95), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove96), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove139), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove101), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove123), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove102), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove134), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove103), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove124), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove104), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove140), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove109), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove127), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove110), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove136), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove111), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove128), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove112)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-667523) 33554432, #[(⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44463, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove80), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove141), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove89), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove117), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove90), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove131), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove91), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove118), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove92), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove138), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove93), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove119), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove94), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove132), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove95), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove120), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove96), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove142), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove105), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove125), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove106), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove135), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove107), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove126), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove108), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove140), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove109), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove127), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove110), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove136), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove111), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove128), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove112)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1919, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-247087) 16777216, #[(⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove80), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove143), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove97), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove121), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove98), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove133), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove99), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove122), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove100), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove139), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove101), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove123), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove102), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove134), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove103), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove124), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove104), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove142), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove105), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove125), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove106), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove135), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove107), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove126), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove108), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove140), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove109), (target206, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove127), (target210, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove110), (target207, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove136), (target212, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove111), (target215, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove128), (target216, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove112)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1919, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-217075) 33554432, #[(⟨6, 1919, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48767, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122623, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove144), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove81), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove82), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove83), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove84), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove85), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove86), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove87), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove88), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove89), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove90), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove91), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove92), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove93), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove94), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove95), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove96), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove97), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove98), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove99), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove100), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove101), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove102), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove103), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove104), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove105), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove106), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove107), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove108), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove109), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove110), (target211, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove111), (target217, EN.Certificate.ReplayDegreeMaskMoves.Rows12672.maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12752

module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08256
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08304

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys24 : List PatternKey := [⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (2874 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (2874 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (2936 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (2936 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (3898 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (3898 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6577, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (6577 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (6577 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (6828 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (6828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7088, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (7088 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (7088 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (7089 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (7089 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (7090 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (7090 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (7092 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (7092 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (7740 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (7740 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (7860 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (7860 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (7862 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (7862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (7864 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (7864 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (7868 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (7868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (40498 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (40498 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (40502 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (40502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (40564 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (40564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (42101 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (42220 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (42220 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (42414 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (42414 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (43889 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (43889 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (43892 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (43892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (44340 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (44340 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (44348 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (44460 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (44460 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (44476 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (44856 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (44856 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (48044 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (48044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (48048 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (48048 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (48692 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (48692 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (59065 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (59065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (59066 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (59066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 5, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[81]? = some ⟨5, 62, 1, 5, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 5, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[83]? = some ⟨5, 62, 1, 5, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 5, #[0, 0, 1, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[86]? = some ⟨5, 62, 1, 5, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 5, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[90]? = some ⟨5, 62, 1, 5, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 5, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[95]? = some ⟨5, 62, 1, 5, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys126[25]? = some ⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys246[26]? = some ⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[25]? = some ⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys693[19]? = some ⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys693[37]? = some ⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[43]? = some ⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[71]? = some ⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[36]? = some ⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[64]? = some ⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[42]? = some ⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[68]? = some ⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[47]? = some ⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[48]? = some ⟨6, 922, 3, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[49]? = some ⟨6, 922, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[50]? = some ⟨6, 922, 3, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[51]? = some ⟨6, 922, 3, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[52]? = some ⟨6, 922, 3, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[55]? = some ⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[56]? = some ⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[57]? = some ⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[58]? = some ⟨6, 922, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[59]? = some ⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 926, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[51]? = some ⟨6, 926, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[21]? = some ⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 956, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys956[50]? = some ⟨6, 956, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[100]? = some ⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[49]? = some ⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1788[31]? = some ⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[88]? = some ⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1884[12]? = some ⟨6, 1884, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1884[38]? = some ⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[99]? = some ⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[134]? = some ⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[26]? = some ⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[65]? = some ⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[113]? = some ⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[155]? = some ⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[24]? = some ⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[70]? = some ⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[148]? = some ⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[193]? = some ⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 6577, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 6577, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 7088, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 7088, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[3]? = some ⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[3]? = some ⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[3]? = some ⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[3]? = some ⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[2]? = some ⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[3]? = some ⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[2]? = some ⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[3]? = some ⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-764087) 16777216, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove15), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-7641833) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove31), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove16), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1285213) 16777216, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove39), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove23), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove35), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove24), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove127), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (6932947) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 693, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove43), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove17), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove32), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove18), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove127), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove25), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove115), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove26), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1928251) 67108864, #[(⟨5, 62, 1, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 2, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 6, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove9), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove45), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove19), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove33), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove20), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove44), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove21), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove34), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove22), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove41), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove27), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove37), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove28), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove117), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove29), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove38), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove30)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (23203) 33554432, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-341665) 1048576, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove128), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove129), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove130), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (584971) 16777216, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove129), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (4643205) 67108864, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (9125747) 67108864, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove104), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove98), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove130), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-42275) 4194304, #[(⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove109), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove130), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove131), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-2621249) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove47), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove63), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1643307) 8388608, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove79), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove48), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove87), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove64), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1588199) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove95), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove49), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove80), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove50), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove99), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove65), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove88), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove66), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (6418607) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7088, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove103), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove51), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove81), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove52), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove96), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove53), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove82), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove54), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove105), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove67), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove89), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove68), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove100), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove69), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove90), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove70), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (715755) 67108864, #[(⟨6, 922, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44348, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7860, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15276, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44856, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove46), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove107), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove55), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove83), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove56), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove97), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove57), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove84), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove58), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove120), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove59), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove85), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove60), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove119), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove61), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove86), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove62), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove108), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove71), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove91), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove72), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove101), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove73), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove92), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove74), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove106), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove75), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove93), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove76), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove102), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove77), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove94), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08256.maskMove78)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows08304

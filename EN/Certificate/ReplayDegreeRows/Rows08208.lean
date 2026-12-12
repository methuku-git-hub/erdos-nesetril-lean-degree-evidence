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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08064
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows08208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys28 : List PatternKey := [⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsWithActionsOK (2047 : ActiveMask 4) ReplayCompact.Counts6.actions113 keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsWithActionsOK_sound (2047 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions113 ReplayCompact.Counts6.actionsOK113 _ keysOK28⟩

def keys29 : List PatternKey := [⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK29⟩

def keys30 : List PatternKey := [⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK30⟩

def keys31 : List PatternKey := [⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK31 : sharedTargetsWithActionsOK (6007 : ActiveMask 4) ReplayCompact.Counts6.actions134 keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsWithActionsOK_sound (6007 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions134 ReplayCompact.Counts6.actionsOK134 _ keysOK31⟩

def keys32 : List PatternKey := [⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK32 : sharedTargetsWithActionsOK (6014 : ActiveMask 4) ReplayCompact.Counts6.actions137 keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsWithActionsOK_sound (6014 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions137 ReplayCompact.Counts6.actionsOK137 _ keysOK32⟩

def keys33 : List PatternKey := [⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsWithActionsOK (6015 : ActiveMask 4) ReplayCompact.Counts6.actions138 keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ keysOK33⟩

def keys34 : List PatternKey := [⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK34⟩

def keys35 : List PatternKey := [⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK35⟩

def keys36 : List PatternKey := [⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK36⟩

def keys37 : List PatternKey := [⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsWithActionsOK (7167 : ActiveMask 4) ReplayCompact.Counts6.actions148 keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ keysOK37⟩

def keys38 : List PatternKey := [⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK38 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK38⟩

def keys39 : List PatternKey := [⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsWithActionsOK (8159 : ActiveMask 4) ReplayCompact.Counts6.actions150 keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsWithActionsOK_sound (8159 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions150 ReplayCompact.Counts6.actionsOK150 _ keysOK39⟩

def keys40 : List PatternKey := [⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (2559 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (2559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (2874 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (2874 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (2936 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (2936 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (3055 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (3055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (3071 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (3071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (3898 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (3898 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (6577 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (6577 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (6895 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (6895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (6911 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (6911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (7089 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (7089 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (7090 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (7090 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (7092 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (7092 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (7159 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (7159 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (7167 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (7167 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (7740 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (7740 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (7862 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (7862 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (7864 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (7864 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (7868 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (7868 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (39535 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (39535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (39671 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (39671 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (39679 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (39679 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (39927 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (39927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (39935 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (39935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (40498 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (40498 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (40502 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (40502 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (40564 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (40564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (40566 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (40566 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (41967 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (41967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (41983 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (41983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (42101 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (42220 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (42220 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (42414 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (42414 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (42415 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (42415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (42431 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (42431 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (42493 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (42493 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (42495 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (42495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (43889 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (43889 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (43892 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (43892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (43895 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (43895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (43903 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (44031 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (44031 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (44348 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (44348 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (44460 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (44460 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (44476 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def keys91 : List PatternKey := [⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK91 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys91 = true := by
  decide +kernel

def targetPart91 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys91, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK91⟩

def keys92 : List PatternKey := [⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK92 : sharedTargetsOK_seven (44541 : ActiveMask 5) keys92 = true := by
  decide +kernel

def targetPart92 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys92, sharedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK92⟩

def keys93 : List PatternKey := [⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK93 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys93 = true := by
  decide +kernel

def targetPart93 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys93, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK93⟩

def keys94 : List PatternKey := [⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK94 : sharedTargetsOK_seven (48044 : ActiveMask 5) keys94 = true := by
  decide +kernel

def targetPart94 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys94, sharedTargetsOK_seven_sound (48044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK94⟩

def keys95 : List PatternKey := [⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK95 : sharedTargetsOK_seven (48048 : ActiveMask 5) keys95 = true := by
  decide +kernel

def targetPart95 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys95, sharedTargetsOK_seven_sound (48048 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK95⟩

def keys96 : List PatternKey := [⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK96 : sharedTargetsOK_seven (48052 : ActiveMask 5) keys96 = true := by
  decide +kernel

def targetPart96 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys96, sharedTargetsOK_seven_sound (48052 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK96⟩

def keys97 : List PatternKey := [⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK97 : sharedTargetsOK_seven (48061 : ActiveMask 5) keys97 = true := by
  decide +kernel

def targetPart97 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys97, sharedTargetsOK_seven_sound (48061 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK97⟩

def keys98 : List PatternKey := [⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK98 : sharedTargetsOK_seven (48063 : ActiveMask 5) keys98 = true := by
  decide +kernel

def targetPart98 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys98, sharedTargetsOK_seven_sound (48063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK98⟩

def keys99 : List PatternKey := [⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK99 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys99 = true := by
  decide +kernel

def targetPart99 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys99, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK99⟩

def keys100 : List PatternKey := [⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK100 : sharedTargetsOK_seven (48127 : ActiveMask 5) keys100 = true := by
  decide +kernel

def targetPart100 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys100, sharedTargetsOK_seven_sound (48127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK100⟩

def keys101 : List PatternKey := [⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK101 : sharedTargetsOK_seven (48573 : ActiveMask 5) keys101 = true := by
  decide +kernel

def targetPart101 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys101, sharedTargetsOK_seven_sound (48573 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK101⟩

def keys102 : List PatternKey := [⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK102 : sharedTargetsOK_seven (48575 : ActiveMask 5) keys102 = true := by
  decide +kernel

def targetPart102 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys102, sharedTargetsOK_seven_sound (48575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK102⟩

def keys103 : List PatternKey := [⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK103 : sharedTargetsOK_seven (48637 : ActiveMask 5) keys103 = true := by
  decide +kernel

def targetPart103 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys103, sharedTargetsOK_seven_sound (48637 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK103⟩

def keys104 : List PatternKey := [⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK104 : sharedTargetsOK_seven (48639 : ActiveMask 5) keys104 = true := by
  decide +kernel

def targetPart104 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys104, sharedTargetsOK_seven_sound (48639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK104⟩

def keys105 : List PatternKey := [⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK105 : sharedTargetsOK_seven (48692 : ActiveMask 5) keys105 = true := by
  decide +kernel

def targetPart105 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys105, sharedTargetsOK_seven_sound (48692 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK105⟩

def keys106 : List PatternKey := [⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK106 : sharedTargetsOK_seven (48694 : ActiveMask 5) keys106 = true := by
  decide +kernel

def targetPart106 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys106, sharedTargetsOK_seven_sound (48694 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK106⟩

def keys107 : List PatternKey := [⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK107 : sharedTargetsOK_seven (48702 : ActiveMask 5) keys107 = true := by
  decide +kernel

def targetPart107 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys107, sharedTargetsOK_seven_sound (48702 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK107⟩

def keys108 : List PatternKey := [⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK108 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys108 = true := by
  decide +kernel

def targetPart108 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys108, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK108⟩

def keys109 : List PatternKey := [⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK109 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys109 = true := by
  decide +kernel

def targetPart109 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys109, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK109⟩

def keys110 : List PatternKey := [⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK110 : sharedTargetsOK_seven (48758 : ActiveMask 5) keys110 = true := by
  decide +kernel

def targetPart110 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys110, sharedTargetsOK_seven_sound (48758 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK110⟩

def keys111 : List PatternKey := [⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK111 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys111 = true := by
  decide +kernel

def targetPart111 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys111, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK111⟩

def keys112 : List PatternKey := [⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK112 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys112 = true := by
  decide +kernel

def targetPart112 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys112, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK112⟩

def keys113 : List PatternKey := [⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK113 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys113 = true := by
  decide +kernel

def targetPart113 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys113, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK113⟩

def keys114 : List PatternKey := [⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK114 : sharedTargetsOK_seven (48830 : ActiveMask 5) keys114 = true := by
  decide +kernel

def targetPart114 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys114, sharedTargetsOK_seven_sound (48830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK114⟩

def keys115 : List PatternKey := [⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK115 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys115 = true := by
  decide +kernel

def targetPart115 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys115, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK115⟩

def keys116 : List PatternKey := [⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK116 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys116 = true := by
  decide +kernel

def targetPart116 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys116, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK116⟩

def keys117 : List PatternKey := [⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK117 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys117 = true := by
  decide +kernel

def targetPart117 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys117, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK117⟩

def keys118 : List PatternKey := [⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK118 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys118 = true := by
  decide +kernel

def targetPart118 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys118, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK118⟩

def keys119 : List PatternKey := [⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK119 : sharedTargetsOK_seven (49087 : ActiveMask 5) keys119 = true := by
  decide +kernel

def targetPart119 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys119, sharedTargetsOK_seven_sound (49087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK119⟩

def keys120 : List PatternKey := [⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK120 : sharedTargetsOK_seven (49150 : ActiveMask 5) keys120 = true := by
  decide +kernel

def targetPart120 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys120, sharedTargetsOK_seven_sound (49150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK120⟩

def keys121 : List PatternKey := [⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK121 : sharedTargetsOK_seven (49151 : ActiveMask 5) keys121 = true := by
  decide +kernel

def targetPart121 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys121, sharedTargetsOK_seven_sound (49151 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK121⟩

def keys122 : List PatternKey := [⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK122 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys122 = true := by
  decide +kernel

def targetPart122 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys122, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK122⟩

def keys123 : List PatternKey := [⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK123 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys123 = true := by
  decide +kernel

def targetPart123 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys123, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK123⟩

def keys124 : List PatternKey := [⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK124 : sharedTargetsOK_seven (59065 : ActiveMask 5) keys124 = true := by
  decide +kernel

def targetPart124 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys124, sharedTargetsOK_seven_sound (59065 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK124⟩

def keys125 : List PatternKey := [⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK125 : sharedTargetsOK_seven (59066 : ActiveMask 5) keys125 = true := by
  decide +kernel

def targetPart125 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys125, sharedTargetsOK_seven_sound (59066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK125⟩

def keys126 : List PatternKey := [⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK126 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys126 = true := by
  decide +kernel

def targetPart126 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys126, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK126⟩

def keys127 : List PatternKey := [⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK127 : sharedTargetsOK_seven (59069 : ActiveMask 5) keys127 = true := by
  decide +kernel

def targetPart127 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys127, sharedTargetsOK_seven_sound (59069 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK127⟩

def keys128 : List PatternKey := [⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK128 : sharedTargetsOK_seven (59070 : ActiveMask 5) keys128 = true := by
  decide +kernel

def targetPart128 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys128, sharedTargetsOK_seven_sound (59070 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK128⟩

def keys129 : List PatternKey := [⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK129 : sharedTargetsOK_seven (59071 : ActiveMask 5) keys129 = true := by
  decide +kernel

def targetPart129 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys129, sharedTargetsOK_seven_sound (59071 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK129⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[102]? = some ⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[104]? = some ⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[108]? = some ⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[112]? = some ⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[242]? = some ⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[243]? = some ⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys126[32]? = some ⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys246_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys246[37]? = some ⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys254[32]? = some ⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys693_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys693[55]? = some ⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys701[127]? = some ⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys762[92]? = some ⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys766[87]? = some ⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[195]? = some ⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[196]? = some ⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[197]? = some ⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[198]? = some ⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys767[199]? = some ⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[3]? = some ⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[4]? = some ⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys922_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys922[5]? = some ⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys926[3]? = some ⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys954_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys954[64]? = some ⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys956[2]? = some ⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys958[40]? = some ⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1751_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1751[82]? = some ⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1783_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1783[66]? = some ⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1788[38]? = some ⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[95]? = some ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1884_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1884[16]? = some ⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1885[148]? = some ⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1916_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1916[33]? = some ⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1917_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1917[169]? = some ⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[169]? = some ⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[171]? = some ⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[28]? = some ⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2013_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2013[77]? = some ⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2014_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2014[155]? = some ⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2015_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2015[200]? = some ⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart91.property _
    (List.mem_of_getElem? (show keys91[0]? = some ⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart92.property _
    (List.mem_of_getElem? (show keys92[0]? = some ⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart93.property _
    (List.mem_of_getElem? (show keys93[0]? = some ⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart94.property _
    (List.mem_of_getElem? (show keys94[0]? = some ⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart95.property _
    (List.mem_of_getElem? (show keys95[0]? = some ⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart96.property _
    (List.mem_of_getElem? (show keys96[0]? = some ⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart97.property _
    (List.mem_of_getElem? (show keys97[0]? = some ⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart98.property _
    (List.mem_of_getElem? (show keys98[0]? = some ⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart99.property _
    (List.mem_of_getElem? (show keys99[0]? = some ⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart100.property _
    (List.mem_of_getElem? (show keys100[0]? = some ⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart101.property _
    (List.mem_of_getElem? (show keys101[0]? = some ⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart102.property _
    (List.mem_of_getElem? (show keys102[0]? = some ⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart103.property _
    (List.mem_of_getElem? (show keys103[0]? = some ⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart104.property _
    (List.mem_of_getElem? (show keys104[0]? = some ⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart105.property _
    (List.mem_of_getElem? (show keys105[0]? = some ⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart106.property _
    (List.mem_of_getElem? (show keys106[0]? = some ⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart107.property _
    (List.mem_of_getElem? (show keys107[0]? = some ⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart108.property _
    (List.mem_of_getElem? (show keys108[0]? = some ⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart109.property _
    (List.mem_of_getElem? (show keys109[0]? = some ⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart110.property _
    (List.mem_of_getElem? (show keys110[0]? = some ⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart111.property _
    (List.mem_of_getElem? (show keys111[0]? = some ⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart112.property _
    (List.mem_of_getElem? (show keys112[0]? = some ⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart113.property _
    (List.mem_of_getElem? (show keys113[0]? = some ⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart114.property _
    (List.mem_of_getElem? (show keys114[0]? = some ⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart115.property _
    (List.mem_of_getElem? (show keys115[0]? = some ⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart116.property _
    (List.mem_of_getElem? (show keys116[0]? = some ⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart117.property _
    (List.mem_of_getElem? (show keys117[0]? = some ⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart118.property _
    (List.mem_of_getElem? (show keys118[0]? = some ⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart119.property _
    (List.mem_of_getElem? (show keys119[0]? = some ⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart120.property _
    (List.mem_of_getElem? (show keys120[0]? = some ⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart121.property _
    (List.mem_of_getElem? (show keys121[0]? = some ⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart122.property _
    (List.mem_of_getElem? (show keys122[0]? = some ⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart123.property _
    (List.mem_of_getElem? (show keys123[0]? = some ⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart124.property _
    (List.mem_of_getElem? (show keys124[0]? = some ⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart125.property _
    (List.mem_of_getElem? (show keys125[0]? = some ⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart126.property _
    (List.mem_of_getElem? (show keys126[0]? = some ⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart127.property _
    (List.mem_of_getElem? (show keys127[0]? = some ⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart128.property _
    (List.mem_of_getElem? (show keys128[0]? = some ⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart129.property _
    (List.mem_of_getElem? (show keys129[0]? = some ⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-223881) 67108864, #[(⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove57), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove58), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove35), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove97), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove36), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove111), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove39), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove52), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove40), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 3 ⟨255, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-980429) 67108864, #[(⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 7103, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 7103, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 8157, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 8159, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8159, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove33), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove62), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove41), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove53), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove99), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove60), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove43), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove100), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove44), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove63), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove45), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove101), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove46), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove112), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove120), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove56), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove119)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00255.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-982201) 67108864, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove64), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove68), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove76), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-121) 4096, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3071, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove82), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove65), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove84), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove69), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-352221) 33554432, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove90), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove91), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove66), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove83), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove67), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove92), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove70), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove85), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove71), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-352221) 33554432, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6911, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7167, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1126887) 67108864, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43903, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44031, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48061, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove95), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove72), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove86), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove117), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove93), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove74), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove87), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove75), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove96), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove76), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove88), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove77), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove94), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove78), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove89), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove79), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨767, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-6911) 524288, #[(⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48830, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48895, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49087, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49150, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49151, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove0), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove1), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove2), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove3), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove4), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove5), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove6), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove7), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove8), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove9), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove10), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove11), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove12), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove13), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove14), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove15), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove16), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove17), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove18), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove19), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove20), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove21), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove22), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove23), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove24), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove25), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove26), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove27), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove28), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove29), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove30), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove31), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00767.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-5650923) 67108864, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove122), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove126), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (4421091) 67108864, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove138), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove123), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove140), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove127), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove144), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2951517) 33554432, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove121), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove146), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove130), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove142), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove131), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove148), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove134), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove144), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove135), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (829135) 33554432, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove150), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove151), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove124), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove139), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove125), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove152), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove128), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove141), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove129), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove147), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove132), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove143), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove133), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove149), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove136), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove145), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove137)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (829135) 33554432, #[(⟨5, 62, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (1731773) 67108864, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2874, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7740, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44348, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44460, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59065, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove154), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove158), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove162), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove166), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove170), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove174), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove178), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove182), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-14182305) 67108864, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2936, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3898, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7868, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44476, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove186), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove155), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove188), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove159), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove190), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove163), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove192), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove167), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove194), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove171), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove196), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove175), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove198), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove179), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove200), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove183), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨922, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1514555) 67108864, #[(⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 922, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6577, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7090, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44462, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48692, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48756, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15276, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48052, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59069, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59070, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59071, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove153), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove202), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove156), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove187), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove157), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove203), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove160), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove189), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove161), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove204), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove164), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove191), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove165), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove205), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove168), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove193), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove169), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove206), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove172), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove195), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove173), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove207), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove176), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove197), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove177), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove208), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove180), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove199), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove181), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove209), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove184), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove201), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08064.maskMove185)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00922.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows08208

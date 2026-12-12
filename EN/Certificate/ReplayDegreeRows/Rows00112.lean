module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows00112

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[3, 2, 1, 0], #[3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys30_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys30[44]? = some ⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[1]? = some ⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[6]? = some ⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[17]? = some ⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[20]? = some ⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[26]? = some ⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[36]? = some ⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[52]? = some ⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[55]? = some ⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[61]? = some ⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[71]? = some ⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[87]? = some ⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[92]? = some ⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size4.keys31[99]? = some ⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys62_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys62[79]? = some ⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[0]? = some ⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[16]? = some ⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[53]? = some ⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[74]? = some ⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[95]? = some ⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[211]? = some ⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys63[232]? = some ⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys126_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys126[44]? = some ⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[0]? = some ⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[8]? = some ⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[24]? = some ⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys127_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys127[40]? = some ⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[0]? = some ⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[58]? = some ⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[79]? = some ⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[174]? = some ⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[190]? = some ⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys187[211]? = some ⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[55]? = some ⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys221[110]? = some ⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[0]? = some ⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[21]? = some ⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[34]? = some ⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[55]? = some ⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[76]? = some ⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[97]? = some ⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[139]? = some ⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[236]? = some ⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[249]? = some ⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys223[270]? = some ⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[0]? = some ⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[58]? = some ⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[87]? = some ⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[108]? = some ⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys254[173]? = some ⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[0]? = some ⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[12]? = some ⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[33]? = some ⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[61]? = some ⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[98]? = some ⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys255[190]? = some ⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[0]? = some ⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[16]? = some ⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[28]? = some ⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[41]? = some ⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[83]? = some ⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[96]? = some ⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys495_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys495[112]? = some ⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[0]? = some ⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[24]? = some ⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[61]? = some ⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys511_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys511[77]? = some ⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (3691209) 33554432, #[(⟨4, 30, 1, 4, #[0, 0, 0, 0]⟩, 1), (⟨4, 30, 1, 4, #[0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 6, #[0, 0, 0, 0, 0]⟩, -3), (⟨5, 126, 1, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 8, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target14, maskMove1), (target22, maskMove2), (target33, maskMove3), (target47, maskMove4), (target34, maskMove5), (target47, maskMove6), (target47, maskMove7), (target62, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-167153) 2097152, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove9), (target15, maskMove10), (target23, maskMove11), (target35, maskMove12), (target50, maskMove13), (target35, maskMove14), (target50, maskMove15), (target56, maskMove16), (target63, maskMove17)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-167153) 2097152, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-3505913) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove18), (target30, maskMove19), (target35, maskMove12), (target35, maskMove20), (target50, maskMove13), (target49, maskMove21), (target56, maskMove16), (target56, maskMove22), (target63, maskMove17)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-3505913) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-3316581) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove23), (target16, maskMove10), (target24, maskMove11), (target36, maskMove12), (target51, maskMove13), (target38, maskMove14), (target52, maskMove15), (target58, maskMove24), (target64, maskMove17)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-771153) 8388608, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove23), (target17, maskMove25), (target24, maskMove11), (target39, maskMove20), (target51, maskMove13), (target40, maskMove26), (target52, maskMove15), (target59, maskMove22), (target64, maskMove17)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-5146969) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove23), (target28, maskMove19), (target36, maskMove12), (target39, maskMove20), (target51, maskMove13), (target48, maskMove21), (target58, maskMove24), (target59, maskMove22), (target64, maskMove17)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2748621) 8388608, #[(⟨4, 31, 0, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove23), (target31, maskMove27), (target38, maskMove14), (target40, maskMove26), (target52, maskMove15), (target48, maskMove21), (target58, maskMove24), (target59, maskMove22), (target64, maskMove17)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (9279) 2097152, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, maskMove23), (target18, maskMove10), (target25, maskMove11), (target35, maskMove28), (target53, maskMove13), (target41, maskMove29), (target55, maskMove15), (target56, maskMove24), (target65, maskMove17)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-4133929) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove23), (target20, maskMove25), (target25, maskMove11), (target42, maskMove20), (target53, maskMove13), (target44, maskMove26), (target55, maskMove15), (target60, maskMove30), (target65, maskMove17)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (18845) 4194304, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove23), (target27, maskMove19), (target35, maskMove28), (target42, maskMove20), (target53, maskMove13), (target45, maskMove21), (target56, maskMove24), (target60, maskMove30), (target65, maskMove17)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-5749573) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove23), (target32, maskMove27), (target41, maskMove29), (target44, maskMove26), (target55, maskMove15), (target45, maskMove21), (target56, maskMove24), (target60, maskMove30), (target65, maskMove17)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-3061365) 33554432, #[(⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove23), (target19, maskMove10), (target26, maskMove11), (target37, maskMove28), (target54, maskMove13), (target37, maskMove29), (target54, maskMove15), (target57, maskMove24), (target66, maskMove17)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-20924497) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -2), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove23), (target21, maskMove25), (target26, maskMove11), (target43, maskMove20), (target54, maskMove13), (target43, maskMove26), (target54, maskMove15), (target61, maskMove22), (target66, maskMove17)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-6487431) 67108864, #[(⟨4, 31, 1, 2, #[0, 0, 0, 0]⟩, 1), (⟨4, 31, 1, 2, #[0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 6, #[0, 0, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove18), (target29, maskMove19), (target37, maskMove28), (target43, maskMove20), (target54, maskMove13), (target46, maskMove21), (target57, maskMove24), (target61, maskMove22), (target66, maskMove17)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows00112

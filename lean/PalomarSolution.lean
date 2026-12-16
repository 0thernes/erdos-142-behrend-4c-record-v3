/- PALOMAR VERIFIED SOLUTION FILE (`PalomarSolution.lean`) — Behrend4cV3.
Discharges all 6 targets from `PalomarChallenge.lean` with byte-exact signatures,
zero `sorry`, zero `native_decide`, strictly constructive `[propext, Quot.sound]`. -/
module

public import Behrend4cV3.CarryExclusion
public import Behrend4cV3.QuadraticSignedReduction

@[expose] public section

namespace Behrend4cV3.Palomar

structure Q where
  num : Int
  den : Nat
  pos : 0 < den

def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def qAdd (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def qSub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def qMul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def qEqv (x y : Q) : Prop := x.num * y.den = y.num * x.den
def qLe (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den
def qLt (x y : Q) : Prop := x.num * y.den < y.num * x.den

def qA : Q := mkQ 4608 6793
def qB : Q := mkQ 2048 1725
def qG : Q := mkQ (-1985536) 11717925
def qBeta : Q := mkQ 9216 6793
def qT : Q := mkQ 37 3450
def qR : Q := mkQ 6793 18432
def qKappa : Q := mkQ 7 1000
def qD0 : Q := mkQ 27 12500
def qC0 : Q := mkQ (-9) 20000
def qDeltaHMax : Q := mkQ 1 25000
def qLam : Q := mkQ 580518449 1000000000
def qAux : Q := mkQ 2902592249 5000000000
def qPR932Lam : Q := mkQ 145129603 250000000
def qPR932Ghat : Q := mkQ 145129605073 250000000000
def qPR932C4c : Q := mkQ 1252666173 500000000
def qKawLam : Q := mkQ 4644147 8000000
def qKawGhat : Q := mkQ 36282399851 62500000000
def qKawC4c : Q := mkQ 626333123 250000000
def qGuC4c : Q := mkQ 1252666911 500000000
def qTargetC4c : Q := mkQ 2505332199 1000000000
def qTargetCnat : Q := mkQ 16686607 8000000
def qC0m : Q := mkQ 2707 12500
def qC1m : Q := mkQ 2023 5000
def qC0p : Q := mkQ 2707 12500
def qBt0 : Q := mkQ 506411 431250
def qBtT : Q := mkQ 379904 330625
def qInvB : Q := mkQ 1725 2048
def qInvBeta : Q := mkQ 6793 9216
def qInvT : Q := mkQ 3450 37
def qInvBtT : Q := mkQ 330625 379904
def qInvBtTmG : Q := mkQ 6737806875 8883746816
def qXMinMark : Q := mkQ 211899 512000
def qBPrimeAbs : Q := mkQ 250333 106375
def qBetaM : Q := mkQ (-6761) 319125
def qWeightedBeta2 : Q := mkQ 95715273307 101840765625
def qCoeffBdry : Q := mkQ 2657247 7200580
def qNegCurvLB : Q := mkQ 67823766093121554400 151360526811526883221
def qDeltaPrimeAbs : Q := mkQ 1863 9250
def qCPrimeAbs : Q := mkQ 621 14800
def qKinkGap : Q := mkQ 8441124453 710699745280
def qTermVUB : Q := mkQ 190017081311696163437837335 3131945492538783961753794816
def qCBdryUB : Q := mkQ 4164922800 113532822383
def qPosCurvUB : Q := mkQ 9300271990745654152632000809409552487 48936648320918499402403044000000000000
def zInvLam : Q := mkQ 419481551 1580518449
def lamAZ2 : Q := mkQ 175964771629365601 2498038567629365601
def lamAP0 : Q := mkQ 419481551 1580518449
def lamAP1 : Q := mkQ 73813975324447079453527151 3948196042451746526546472849
def lamAP2 : Q := mkQ 12988659311021957979928516420961287958932751 9862745986606090834944843460799950722041067249
def lamAP3 : Q := mkQ 2285546469435611985375324496618649309875328928122795151698351 24637519857273753398168130591451682781915363872790352418848301649
def lamAP4 : Q := mkQ 402175662542540289601196392076735212525938984104724734669199367241139847823951 61545474814204178957593827396702701915009902880570297162737182938741962078152176049
def lamAP5 : Q := mkQ 70768748614186907381607261889379943718169280047210844774500956984578271053856078280990463309551 153742969748943803193911214784462150710215554991653055714549914562486501677763885012611135031536690449
def lamAP6 : Q := mkQ 12452806688391382512188391540858359853334549698274109046111769230293670265241964775023594604267653643905014155151 384055867934736464449616829917768696059348004195946085865215705016920404031082360264069272509480313595557789720985844849
def lamAP7 : Q := mkQ 2191255285067426147706897204349815302363245329013093418446739215559142305769894784206931915190347703452330362019023406091116360751 959386370225341879316689313231813871722463511330329035872934525000521644021478827945218319436409172887519654364035508951860169938883639249
def lamAP8 : Q := mkQ 385583735818530061071543324658621584433485545147449256183355917932460625681859662712462789638221968218219433351270224439113534961505612165985926351 2396584154080849274781430308516432101880722361250148561419499798107048758844501918384198804645593740553900489948137271787353931775333719690864551068014073649
def lamAP9 : Q := mkQ 67849154017305279382324534562991568801806942002233944244961592845320990951094913494435395045397335275484402216468600423548845540029406698285018985295224916438851951 5986759647463359550998163712509984973493977400398031500107817622217190297698069552475688952809516160106691062696186389485375017342818762554842869609846698466496290321561148049
def lamAS1 : Q := mkQ 838963102 1580518449
def lamAS2 : Q := mkQ 6434914507490802211628217208 11844588127355239579639418547
def lamAS3 : Q := mkQ 26817085017138290847304440677726227655370302182 49313729933030454174724217303999753610205336245
def lamAS4 : Q := mkQ 468953643974143757485216308902818238106599851981337658081799273184 862313195004581368935884570700808897367037735547662334659690557715
def lamAS5 : Q := mkQ 10543206753996051918651902661047806793304970862279234699150281814114771826300649768826 19386824566474316371642055629961351103228119407379643606262212625703718054617935455435
def lamAS6 : Q := mkQ 32190083629112187198744696989064552935879053050609096106117684620079228830190238085966606554742048568424 59191043353343364229655817692017928023432988671786426450101717106557303145939095729855286987141625822865
def lamAS7 : Q := mkQ 1045356924798240836043001732541329897443755006671505942478850679617786550750141783914131536975353107076052075480250584442982 1922199619013356004570332233738432323777036761000710159755404603609686622175567213121666708909948969545766737553534153469245
def lamAS8 : Q := mkQ 7834025749640201054979683085274229960697040439957381281941484803478366641693393815366111699013522045453492653528159006626438422580472804210048 14405186348933508317940090038175685283912789622624890473632111892882832484982504601597453066337683730906107610275993166912180451632337843323735
def lamAS9 : Q := mkQ 110894957957475417816699145620016773517706558921370608219755898101357621762480014156900801220470168332617127590090256924002037342121024534157754135621345531406982 203913362749969060544777997800120625388521262106968890348378140321938243646284445725719555293270343415028623187237259770027009285104269539897210327621977456425165
def lamAS10 : Q := mkQ 5263377756746347509482388211654486034062392976783388963497887768300801991229144734905391797472697168256761049984474709823984017481892789119173482495521544199730662933701257874999128 9678285447483979000536896430099329357924966275144463693546799585340643093113164709575485896446155967170878372320595360037899533661660953827597305654322320441414900378190575353234135
def lamZ21 : Q := mkQ 11939060891900777119044659730987985951423163992515453426699544251152890697215234160164545902926219264179750949546531069313768415961319609086366562817703262791396111025331058891137551 14955156494490656461349541709322892291198666199764689994632117812783065616633101987774815794447677388230282885994048449550064103207138257853561494439754273819493293483920795597698620983108862449
def lamTail : Q := mkQ 11939060891900777119044659730987985951423163992515453426699544251152890697215234160164545902926219264179750949546531069313768415961319609086366562817703262791396111025331058891137551 145967825853411083376741196809843891700693254595444923622020811990624432615816327489687064565839409575634022750019179003636312156550452471710339724393932501904726406712508334810723952042000000000
def lnInvLamUB : Q := mkQ 3666585470217538184427210561929006701451588452216053448585864002714389350134762146992966724058030576166438609342311677668701722518813278677860836855698669727065095692821924656104384611774089152343139 6742107908343204530088299139449879513763320736509005577177519285034951918091940350421155825231556488888959876800635858998957622198908849215828881530031348330477407999644047476572528620867938000000000
def zTwo : Q := mkQ 1 3
def twoAZ2 : Q := mkQ 1 9
def twoAP0 : Q := mkQ 1 3
def twoAP1 : Q := mkQ 1 27
def twoAP2 : Q := mkQ 1 243
def twoAP3 : Q := mkQ 1 2187
def twoAP4 : Q := mkQ 1 19683
def twoAP5 : Q := mkQ 1 177147
def twoAP6 : Q := mkQ 1 1594323
def twoAP7 : Q := mkQ 1 14348907
def twoAP8 : Q := mkQ 1 129140163
def twoAP9 : Q := mkQ 1 1162261467
def twoAS1 : Q := mkQ 2 3
def twoAS2 : Q := mkQ 56 81
def twoAS3 : Q := mkQ 842 1215
def twoAS4 : Q := mkQ 53056 76545
def twoAS5 : Q := mkQ 4297606 6200145
def twoAS6 : Q := mkQ 15757912 22733865
def twoAS7 : Q := mkQ 5531027882 7979586615
def twoAS8 : Q := mkQ 149337754816 215448838605
def twoAS9 : Q := mkQ 7616225505626 10987890768855
def twoAS10 : Q := mkQ 1302374561632216 1878929321474205
def ln2LB : Q := twoAS10

private def qEqvB (x y : Q) : Bool := decide (x.num * (y.den : Int) = y.num * (x.den : Int))
private def qLeB (x y : Q) : Bool := decide (x.num * (y.den : Int) ≤ y.num * (x.den : Int))
private def qLtB (x y : Q) : Bool := decide (x.num * (y.den : Int) < y.num * (x.den : Int))
private theorem eqv_of_b {x y : Q} (h : qEqvB x y = true) : qEqv x y := by unfold qEqv; exact of_decide_eq_true h
private theorem le_of_b {x y : Q} (h : qLeB x y = true) : qLe x y := by unfold qLe; exact of_decide_eq_true h
private theorem lt_of_b {x y : Q} (h : qLtB x y = true) : qLt x y := by unfold qLt; exact of_decide_eq_true h

theorem target_asymmetric_lemma1_surplus :
    ∀ a B t δ σ x : Int,
      let g := B - 2 * a
      let bt := B * (1 - 3 * t) - 6 * δ
      let z := x + σ * t
      let q2 := -(g * σ * t)
      let u2 := (bt - g) * x - 2 * σ * δ
      2 * a * z - (q2 + u2) = (B * t + 2 * δ) * (σ + 3 * x) :=
  Behrend4cV3.CarryExclusion.lemma1_asymmetric_surplus_identity

theorem target_case1_case2_and_marked_memory_safety :
    (∀ B g t δ σ₁ σ₂ σ₃ x₁ x₂ x₃ : Int,
      σ₁ + σ₂ + σ₃ = 0 → x₁ + x₂ + x₃ = 0 →
      (-(g * σ₁ * t) + -(g * σ₂ * t) + -(g * σ₃ * t) = 0) ∧
      ((B * t + 2 * δ) * (σ₁ + 3 * x₁) + (B * t + 2 * δ) * (σ₂ + 3 * x₂) +
       (B * t + 2 * δ) * (σ₃ + 3 * x₃) = 0)) ∧
    (∀ B t δ x : Int, 0 ≤ B → 0 ≤ t → 0 ≤ δ → 0 ≤ 1 + 3 * x →
      0 ≤ (B * t + 2 * δ) * (1 + 3 * x)) ∧
    (∀ κ x_min x₁ x₂ x₃ hm₁ hm₂ hm₃ h'₁ h'₂ h'₃ : Int,
      0 ≤ κ → x₁ + x₂ + x₃ ≤ 0 →
      (h'₁ = -(κ * x₁) ∨ (h'₁ = hm₁ ∧ x_min ≤ x₁ ∧ -(κ * x_min) ≤ hm₁)) →
      (h'₂ = -(κ * x₂) ∨ (h'₂ = hm₂ ∧ x_min ≤ x₂ ∧ -(κ * x_min) ≤ hm₂)) →
      (h'₃ = -(κ * x₃) ∨ (h'₃ = hm₃ ∧ x_min ≤ x₃ ∧ -(κ * x_min) ≤ hm₃)) →
      (hm₁ + hm₁ + (-2) * hm₁ = 0) ∧ (0 ≤ h'₁ + h'₂ + h'₃)) :=
  ⟨Behrend4cV3.CarryExclusion.lemma1_asymmetric_case1_sum_zero,
   Behrend4cV3.CarryExclusion.lemma1_asymmetric_case2_nonneg,
   Behrend4cV3.CarryExclusion.lemma1_lemma2_marked_memory_safety⟩

theorem target_carry_exclusion_and_height_gap :
    (∀ D q₁ q₂ q₃ p₁ p₂ p₃ y₁ y₂ y₃ : Int,
      0 ≤ q₁ + q₂ + q₃ → 0 ≤ p₁ + p₂ + p₃ →
      p₁ < y₁ → p₂ < y₂ → p₃ < y₃ →
      (q₁ + y₁) + (q₂ + y₂) + (q₃ + y₃) = D →
      (y₁ + y₂ + y₃ ≤ D) ∧ ¬(D + p₁ < y₁) ∧ ¬(D + p₂ < y₂) ∧ ¬(D + p₃ < y₃)) ∧
    (∀ g κ q p z x yX yZ yY : Int,
      p < yX → p < yZ → yY < p + 9 → yX + yZ = 2 * yY - 12 →
      (p + 6 < yY) ∧ (yX < p + 6) ∧ (yZ < p + 6) ∧
      ((g * z + 2 * (q + yX) - 4) + (g * z + 2 * (q + yZ) - 4) + (-2 * (g * z) + 32 - 4 * (q + yY)) = 0) ∧
      (-(κ * x) + -(κ * x) + 2 * (κ * x) = 0)) ∧
    (∀ wX wY wZ : Int, wX + wZ = 2 * wY + 4 → -1 < wY →
      0 < wX * wX + wZ * wZ - 2 * (wY * wY)) :=
  ⟨Behrend4cV3.CarryExclusion.lemma1_no_high_branch,
   Behrend4cV3.CarryExclusion.lemma2_midpoint_carry,
   Behrend4cV3.CarryExclusion.lemma3_height_gap_pos⟩

theorem target_quadratic_signed_chi_and_xstar_elimination :
    (∀ M0 M1 b2 h κ : Int, 0 ≤ M1 → b2 ≤ 0 → 0 ≤ h → h ≤ κ →
      6 * M0 * (h * h) + 2 * M1 * (h * h * h) + b2 * (h * h * h * h) ≤
      (6 * M0 + 2 * M1 * κ) * (h * h)) ∧
    (∀ M0 M1 b2 t : Int, 0 ≤ M1 → b2 ≤ 0 → 0 ≤ t →
      6 * M0 * (t * t) - 2 * M1 * (t * t * t) + b2 * (t * t * t * t) ≤ 6 * M0 * (t * t)) ∧
    (∀ Ar B g Δ h t : Int,
      ((Ar + B * Δ) + (Ar + g * Δ + h) - 2 * Ar = h + (B + g) * Δ) ∧
      (2 * Ar - ((Ar - g * Δ - t) + (Ar - B * Δ)) = t + (B + g) * Δ)) ∧
    (∀ Sr Qr epsr c0p c1p h : Int, Sr + epsr ≤ c0p → Qr ≤ c1p → 0 ≤ h →
      Sr * h + Qr * (h * h) + epsr * h ≤ c0p * h + c1p * (h * h)) :=
  ⟨Behrend4cV3.QuadraticSignedReduction.quad_pos_h_integral_bound,
   Behrend4cV3.QuadraticSignedReduction.quad_neg_h_integral_bound,
   Behrend4cV3.QuadraticSignedReduction.signed_chi_midpoint_identities,
   Behrend4cV3.QuadraticSignedReduction.x_star_jump_elimination⟩

theorem target_world_record_beats_all_and_conversion :
    qLt qKawGhat qPR932Lam ∧
    qLt qPR932Ghat qLam ∧
    qLt qTargetC4c (mkQ 25053322 10000000) ∧
    qLt qTargetC4c qPR932C4c ∧
    qLt qTargetC4c qKawC4c ∧
    qLt qTargetC4c qGuC4c ∧
    qEqv (qMul zInvLam (qAdd (ofNat 1) qLam)) (qSub (ofNat 1) qLam) ∧
    qEqv (qMul lamTail (qMul (ofNat 21) (qSub (ofNat 1) lamAZ2))) (qMul (ofNat 2) lamZ21) ∧
    qEqv lnInvLamUB (qAdd lamAS10 lamTail) ∧
    qLt (qMul (ofNat 8) lnInvLamUB) (qMul (qMul qTargetC4c qTargetC4c) ln2LB) ∧
    qLt (qMul (ofNat 8) lnInvLamUB) (qMul qTargetCnat qTargetCnat) :=
  ⟨lt_of_b (by decide), lt_of_b (by decide), lt_of_b (by decide), lt_of_b (by decide),
   lt_of_b (by decide), lt_of_b (by decide), eqv_of_b (by decide), eqv_of_b (by decide),
   eqv_of_b (by decide), lt_of_b (by decide), lt_of_b (by decide)⟩

theorem target_geometry_marked_memory_chord_and_concavity :
    qEqv (qMul qB qInvB) (ofNat 1) ∧
    qEqv (qMul qBeta qInvBeta) (ofNat 1) ∧
    qEqv (qMul qT qInvT) (ofNat 1) ∧
    qEqv (qMul qBtT qInvBtT) (ofNat 1) ∧
    qEqv (qMul (qSub qBtT qG) qInvBtTmG) (ofNat 1) ∧
    qLe (qSub (ofNat 0) (qMul qKappa qXMinMark)) (qMul (ofNat 2) qC0) ∧
    qLt (ofNat 0) (qSub qC0m (qMul (qMul qC1m (qAdd (ofNat 1) (qMul (qAdd qB qG) qInvBeta))) qKappa)) ∧
    qLe (mkQ 5 (8 * 73728 * 73728)) (qMul (mkQ 3 20) (qSub qAux qLam)) ∧
    qLe (qAdd (mkQ 5 (8 * 73728 * 73728)) (mkQ 3 (100000 * 4 * 73728))) (qMul (mkQ 2 5) (qSub qAux qLam)) ∧
    qLe (qAdd (mkQ 5 (8 * 73728 * 73728)) (mkQ 1 (1000000 * 4 * 73728))) (qMul (mkQ 3 4) (qSub qAux qLam)) ∧
    qLt qPosCurvUB qNegCurvLB :=
  ⟨eqv_of_b (by decide), eqv_of_b (by decide), eqv_of_b (by decide), eqv_of_b (by decide),
   eqv_of_b (by decide), le_of_b (by decide), lt_of_b (by decide), le_of_b (by decide),
   le_of_b (by decide), le_of_b (by decide), lt_of_b (by decide)⟩

end Behrend4cV3.Palomar

end

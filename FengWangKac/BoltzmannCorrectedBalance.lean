import FengWangKac.BoltzmannCorrectedRate

/-! # Exact integrated balance and Grönwall estimate for the corrected entropy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}

namespace SectorLaw

theorem corrected_balance (hx : SectorLaw (lowEnergy K n) x) (hn : 2 ≤ n)
    (hu : GaussianCurve u T c C a A) (hq : SolvesCutoff (full b γ) u T)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (s D : ℝ) (k : Fin n) (ht : t ∈ Icc 0 T) :
    let X := fun r => (particleForm hn (hard_bounded hb hγ D)).flow r x
    let J := fun r => correctedRate b γ D K R c C A (X r) (u r) k
    IntervalIntegrable J volume 0 t ∧
      correctedEntropy b s c C a A R (X t) (u t) =
        correctedEntropy b s c C a A R x (u 0) + ∫ r in (0:ℝ)..t, J r := by
  intro X J
  have hS := lowEnergy_sector K n
  have hw := hard_bounded hb hγ D
  have hr := hu.hard_reference hb hγ hγ' hq (√(K*n))
  obtain ⟨_,_,hd⟩ := hx.band
  obtain ⟨hi,he⟩ := hS.entropy_balance hn hw hr hd hx.symmetric le_rfl k le_rfl ht.1 ht.2
  obtain ⟨hc,hp⟩ := hx.test_balance hS hn hw (hS.psi_test hR) ht.1
  have hj := (hc.intervalIntegrable (μ := volume) 0 t).const_mul (correctionWeight b c C A)
  refine ⟨hi.add hj,?_⟩
  dsimp only [J,correctedRate,hardEntropyRate,correctedEntropy,X]
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,he,hp]
  simp only [Form.flow_zero]
  ring

theorem corrected_gronwall (hx : SectorLaw (lowEnergy K n) x) (hn : 2 ≤ n)
    (hu : GaussianCurve u T c C a A) (hq : SolvesCutoff (full b γ) u T)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hR : 1 ≤ R)
    (hK : 0 ≤ K) (hd : 2*R^2 ≤ D) (hD : pairCap K n ≤ D)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) (ht : t ∈ Icc 0 T) :
    let X := fun r => (particleForm hn (hard_bounded hb hγ D)).flow r x
    normalizedEntropy (X t) (tensorDensity (u t)) ≤
      correctedEntropy b s c C a A R x (u 0) * exp (growthFactor b γ c C a A s K * R^γ * t) := by
  intro X
  let k : Fin n := ⟨0,by omega⟩
  let g := fun r => correctedRate b γ D K R c C A (X r) (u r) k
  let y := fun r => correctedEntropy b s c C a A R (X r) (u r)
  have hl (r : ℝ) (hr : 0 ≤ r) : SectorLaw (lowEnergy K n) (X r) :=
    hx.flow (lowEnergy_sector K n) hn (hard_bounded hb hγ D) hr
  have hh (r : ℝ) (hr : r ∈ Icc 0 t) :
      0 ≤ y r ∧ g r ≤ growthFactor b γ c C a A s K * R^γ * y r := by
    have h : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
    exact (hl r hr.1).corrected_at hn (hu.density r h) (hu.bounds r h) (hu.slice r)
      hb hγ hγ' hR hK hd hD hs hs' ha k
  have hi := fun r (hr : r ∈ Icc 0 T) =>
    hx.corrected_balance hn hu hq hb hγ hγ' hR s D k hr
  have h := hu.bounds t ht
  refine ((hl t ht.1).entropy_le_corrected hb h s R).trans
    (integral_gronwall (y := y) (g := g) ht.1
      (mul_nonneg (growthFactor_pos hb hs h.decay h.exponent.le hK γ c C).le (by positivity))
      (hi t ht).1 (fun r hr => (hh r hr).1)
      (fun r hr => (hi r ⟨hr.1,hr.2.trans ht.2⟩).2.le) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (hh r ⟨hr.1.le,hr.2⟩).2

end SectorLaw
end FengWangKac.Boltzmann

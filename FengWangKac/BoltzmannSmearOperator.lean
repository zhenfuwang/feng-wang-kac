import FengWangKac.BoltzmannMaxwellWeak

/-! # Gain minus loss for a Gaussian convolution in the original velocity space -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

theorem unit_test_ext {F G : Velocity → ℝ} (hi : Integrable F) (hj : Integrable G)
    (h : ∀ P : UnitTest, (∫ v, P.val v * F v) = ∫ v, P.val v * G v) :
    F =ᵐ[volume] G := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi hj ?_
  intro S hs _
  let P : UnitTest := ⟨S.indicator (fun _ => 1),measurable_const.indicator hs,
    fun v => by by_cases hv : v ∈ S <;> simp [hv]⟩
  have he (φ : Velocity → ℝ) : (∫ v, P.val v * φ v) = ∫ v in S, φ v := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (ae_of_all _ fun v => by
      by_cases hv : v ∈ S <;> simp [P,hv])
  rw [← he,← he,h]

def smearRate (b : Angular) (a : ℝ) (μ : Measure Velocity) (v : Velocity) :=
  b.mass * (smear a (gainLaw b μ μ) v - smear a μ v)

theorem smear_operator [IsProbabilityMeasure μ] (hb : b.Cutoff) (ha : 0 < a) :
    Q (full b 0) (smear a μ) (smear a μ) =ᵐ[volume] smearRate b a μ := by
  haveI := gainLaw_prob (μ := μ) (ν := μ) hb
  have hf := smear_density ha μ
  have hg := smear_density ha (gainLaw b μ μ)
  refine unit_test_ext (Q_integrable (maxwell_frequency hb) hf.integrable hf.integrable)
    ((hg.integrable.sub hf.integrable).const_mul _) ?_
  intro P
  have hi := hf.integrable.bdd_mul P.property.1.aestronglyMeasurable ⟨1,P.property.2⟩
  have hj := hg.integrable.bdd_mul P.property.1.aestronglyMeasurable ⟨1,P.property.2⟩
  rw [maxwell_weak hb hf P]
  unfold reference
  rw [smear_law ha,thermal_gain hb ha]
  simp only [meanTest,smearRate,mul_left_comm (P.val _) b.mass,mul_sub]
  rw [integral_sub (hj.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    smear_integral ha P,smear_integral ha P]

end FengWangKac.Boltzmann

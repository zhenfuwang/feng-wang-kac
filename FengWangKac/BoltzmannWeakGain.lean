import FengWangKac.BoltzmannWeakAngular
import FengWangKac.BoltzmannAngularVariance
import FengWangKac.BoltzmannMeasureEquation

/-! # Identification of the weak cutoff form with the nonlinear gain and loss -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem gainTest_swap (hb : b.Cutoff) (ψ : Velocity → ℝ) (p : Pair) :
    (∫ σ, ψ (outgoing p σ).2 ∂angleLaw b (incoming p)) = gainTest b ψ p.swap := by
  by_cases hp : speed p = 0
  · have he : p.1 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp hp)
    have hh : p.swap = p := Prod.ext he.symm he
    simp only [hh,gainTest,unchanged he,he]
  have hr : (LinearIsometryEquiv.neg ℝ) (incoming p : Velocity) =
      (incoming p.swap : Velocity) := by rw [incoming_swap hp]; rfl
  rw [gainTest,← angle_turn hb (LinearIsometryEquiv.neg ℝ) hr]
  exact integral_congr_ae (ae_of_all _ fun σ => by
    change ψ (outgoing p σ).2 = ψ (outgoing p.swap (-σ)).1
    rw [outgoing_swap]; rfl)

theorem weakPair_cutoff (hb : b.Cutoff) (hc : Continuous ψ) (p : Pair) :
    weakPair b ψ p = (b.mass/2) *
      ((gainTest b ψ p - ψ p.1) + (gainTest b ψ p.swap - ψ p.2)) := by
  haveI := angleLaw_prob hb (incoming p)
  have h₁ : Continuous (fun σ => ψ (outgoing p σ).1) := hc.comp (continuous_outgoing_right p).fst
  have h₂ : Continuous (fun σ => ψ (outgoing p σ).2) := hc.comp (continuous_outgoing_right p).snd
  have hh : Continuous (weakFlux ψ p) := (h₁.add h₂).sub continuous_const
  have hm : Continuous (mirror (incoming p)) :=
    ((axial _).continuous.comp continuous_subtype_val).subtype_mk _
  have he : (∫ σ, mirrorSum (pairSum ψ) p σ ∂angleLaw b (incoming p)) =
      2*((gainTest b ψ p - ψ p.1)+(gainTest b ψ p.swap - ψ p.2)) := by
    change (∫ σ, weakFlux ψ p σ + weakFlux ψ p (mirror (incoming p) σ)
      ∂angleLaw b (incoming p)) = _
    rw [integral_add (angle_integrable hb _ hh)
      (angle_integrable hb _ (show Continuous (fun σ => weakFlux ψ p (mirror (incoming p) σ)) from hh.comp hm)),angle_mirror hb]
    unfold weakFlux pairSum
    simp only [integral_sub (angle_integrable hb _ (h₁.add h₂)) (integrable_const _),
      integral_add (angle_integrable hb _ h₁) (angle_integrable hb _ h₂)]
    rw [gainTest_swap hb,show (∫ _ : Direction, ψ p.1+ψ p.2 ∂angleLaw b (incoming p)) =
      ψ p.1+ψ p.2 by simp]
    unfold gainTest
    ring
  have h := scaled_angleLaw hb (incoming p) (mirrorSum (pairSum ψ) p)
  simp only [smul_eq_mul] at h
  rw [weakPair]
  unfold weakAngle
  rw [← h,he]
  ring

theorem weakRate_cutoff [IsProbabilityMeasure μ] (hb : b.Cutoff) (hc : Continuous ψ)
    (hC : ∀ v, ‖ψ v‖ ≤ C) :
    weakRate b μ ψ = b.mass*(meanTest (gainLaw b μ μ) ψ-meanTest μ ψ) := by
  haveI := gainLaw_prob (μ := μ) (ν := μ) hb
  have hi : Integrable ψ (gainLaw b μ μ) :=
    Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)
  have hj : Integrable ψ μ := Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hC)
  have hk : Integrable (gainTest b ψ) (μ.prod μ) := Integrable.of_bound
    (measurable_gainTest hb hc.measurable).aestronglyMeasurable C (ae_of_all _ (gainTest_bound hb hC))
  let F (p : Pair) := gainTest b ψ p-ψ p.1
  have hF : Integrable F (μ.prod μ) := hk.sub (hj.comp_fst μ)
  have hs : Integrable (fun p : Pair => F p.swap) (μ.prod μ) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hF
  have hh (p : Pair) : weakPair b ψ p = (b.mass/2)*(F p + F p.swap) :=
    weakPair_cutoff hb hc p
  have he : (∫ p, F p ∂μ.prod μ) = meanTest (gainLaw b μ μ) ψ - meanTest μ ψ := by
    rw [meanTest,meanTest,integral_gainLaw hb hi]
    unfold F
    rw [integral_sub hk (hj.comp_fst μ),integral_fun_fst]
    simp
  rw [weakRate]
  simp_rw [hh]
  rw [integral_const_mul,integral_add hF hs,integral_prod_swap,he]
  ring

end FengWangKac.Boltzmann

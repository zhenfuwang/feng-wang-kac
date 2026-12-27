import FengWangKac.BoltzmannUniformRemainder

/-! # A positive density solution with an explicit L¹ modulus of continuity -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

theorem density_positive (h : Clock W L) (hf : PositiveDensity f) (hm : Measurable f)
    (ht : 0 ≤ t) : PositiveDensity (density W L f t) := by
  haveI := velocityLaw_prob hf
  haveI := trajectory_prob (μ := velocityLaw f) h ht
  have hp (v : Velocity) : 0 < density W L f t v :=
    (mul_pos (exp_pos _) (hf.pos v)).trans_le (density_lower _ _ _ _ v)
  refine ⟨hp,?_⟩
  have he := congrArg (fun ρ : Measure Velocity => ρ.real univ) (density_law h hf hm ht)
  dsimp only at he
  rw [measureReal_univ_eq_one (μ := trajectory W L (velocityLaw f) t),Measure.real,velocityLaw,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at he
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => (hp v).le)
    (density_meas W L hm t).aestronglyMeasurable]
  exact he

theorem l1_of_variation (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hm : Measurable f) (hn : Measurable g)
    (hv : VariationBound (velocityLaw f) (velocityLaw g) A) :
    (∫ v, |f v-g v|) ≤ A := by
  let P (v : Velocity) := if g v ≤ f v then (1:ℝ) else -1
  have hp : Measurable P := Measurable.ite (measurableSet_le hn hm)
    measurable_const measurable_const
  have hb (v : Velocity) : ‖P v‖ ≤ 1 := by unfold P; split <;> simp
  have he := hv P hp hb
  rw [velocityLaw_integral hf,velocityLaw_integral hg,
    ← integral_sub (hf.integrable.bdd_mul hp.aestronglyMeasurable ⟨1,hb⟩)
      (hg.integrable.bdd_mul hp.aestronglyMeasurable ⟨1,hb⟩)] at he
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun v => ?_))) he
  dsimp only [P]
  split
  · rw [abs_of_nonneg (sub_nonneg.mpr ‹_›),one_mul,one_mul]
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp ‹_›))]
    ring

theorem density_modulus (h : Clock W L) (hf : PositiveDensity f) (hm : Measurable f)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ v, |density W L f t v-density W L f s v|) ≤ 2*L*‖t-s‖ := by
  haveI := velocityLaw_prob hf
  apply l1_of_variation (density_positive h hf hm ht) (density_positive h hf hm hs)
    (density_meas W L hm t) (density_meas W L hm s)
  rw [density_law h hf hm ht,density_law h hf hm hs]
  exact (trajectory_solves h).variation h hs ht

theorem density_start (h : Clock W L) (hf : PositiveDensity f) (hm : Measurable f)
    (ht : 0 ≤ t) : (∫ v, |density W L f t v - f v|) ≤ 2*L*t := by
  haveI := velocityLaw_prob hf
  apply l1_of_variation (density_positive h hf hm ht) hf (density_meas W L hm t) hm
  rw [density_law h hf hm ht]
  have hv := (trajectory_solves (μ := velocityLaw f) h).variation h le_rfl ht
  rwa [trajectory_zero,sub_zero,Real.norm_of_nonneg ht] at hv

end Uniformization

end FengWangKac.Boltzmann

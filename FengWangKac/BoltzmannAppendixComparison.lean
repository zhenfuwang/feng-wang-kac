import FengWangKac.BoltzmannAppendixDistance

/-! # Comparison in L1 with a growth coefficient depending only on the reference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

theorem Path.comparison (hu : Path b γ u T L) (hq : Path b γ q T M)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 0 ≤ K)
    (hm : ∀ t ∈ Icc 0 T, MixedBound (full b γ) (q t) K) :
    velocityL1 (u T) (q T) ≤ velocityL1 (u 0) (q 0)*exp (K*T) := by
  refine integral_gronwall (y := fun t => velocityL1 (u t) (q t))
    (g := testedIntegral b γ u q T) hu.time hk ?_
    (fun _ _ => velocityL1_nonneg _ _) (fun _ ht => (distance_identity hu hq hb hγ ht).le) ?_
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.time).mpr
      (tested_integrable hu hq hb hγ T).integral_prod_left
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := T))] with t ht
  have ht' := Ioc_subset_Icc_self ht
  have hf := hu.second t ht'
  have hg := hq.second t ht'
  simp only [testedIntegral,testedRate,rhs,freeze_eq u ht',freeze_eq q ht']
  exact kato hb hγ hf hg (hu.nonneg t ht') (hm t ht')
    (sign_test (hf.continuous.measurable.sub hg.continuous.measurable))

theorem equal_of_distance (hf : Continuous f) (hg : Continuous g) (hi : Integrable f)
    (hj : Integrable g) (h : velocityL1 f g ≤ 0) : f = g := by
  have he := (integral_eq_zero_iff_of_nonneg (fun v => abs_nonneg (f v - g v))
    (hi.sub' hj).abs).mp (le_antisymm h (velocityL1_nonneg _ _))
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf hg
  filter_upwards [he] with v hv
  exact sub_eq_zero.mp (abs_eq_zero.mp hv)

theorem Path.restrict (hu : Path b γ u T L) (ht : t ∈ Icc 0 T) :
    Path b γ u t L :=
  ⟨ht.1,fun _ hr => hu.second _ ⟨hr.1,hr.2.trans ht.2⟩,
    fun _ hr => hu.nonneg _ ⟨hr.1,hr.2.trans ht.2⟩,
    fun v => (hu.continuous v).mono (Icc_subset_Icc_right ht.2),
    fun v r hr => hu.equation v r ⟨hr.1,hr.2.trans_le ht.2⟩⟩

end Appendix

end FengWangKac.Boltzmann

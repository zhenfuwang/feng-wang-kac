import FengWangKac.BoltzmannAppendixBootstrap

/-! # Coupled Gaussian height and mass growth for a fixed exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

variable {b₀ : Angular}

def fixedGrowth (b : Angular) (γ s K : ℝ) :=
  max 0 (max (massPrice s * momentCost γ K K * b.betaTwo)
    (upperPrice γ K s K K * b.betaTwo)) + 1

theorem fixedGrowth_pos (b : Angular) (γ s K : ℝ) : 0 < fixedGrowth b γ s K :=
  (le_max_left _ _).trans_lt (lt_add_one _)

theorem fixedGrowth_mass (b : Angular) (γ : ℝ) (hs : 0 ≤ s) (hm : M ≤ K) :
    massPrice s * momentCost γ K M * b.betaTwo ≤ fixedGrowth b γ s K := by
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (moment_mono γ K hm) (massPrice_nonneg hs)) b.second_pos.le
  exact he.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (lt_add_one _).le))

theorem fixedGrowth_height (b : Angular) (γ : ℝ) (hs : 0 ≤ s) (hm : M ≤ K) :
    upperPrice γ K s K M * b.betaTwo < fixedGrowth b γ s K := by
  have he : upperPrice γ K s K M ≤ upperPrice γ K s K K :=
    add_le_add (mul_le_mul_of_nonneg_left (moment_mono γ K hm) (by positivity : 0 ≤ 48*s)) le_rfl
  exact (mul_le_mul_of_nonneg_right he b.second_pos.le).trans_lt
    ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _)))

theorem Orbit.physical_cap (h : Orbit b γ u T s) (ht : t ∈ Icc (0:ℝ) T)
    (he : ∀ v, profile s (u t) v ≤ K) (v : Velocity) : u t v ≤ K := by
  refine le_trans ?_ (he v)
  exact le_mul_of_one_le_left (h.positive ht v).le
    (one_le_exp_iff.mpr (mul_nonneg h.parameter.le (sq_nonneg _)))

theorem Orbit.fixed_step (h : Orbit b γ u T s) (hb : b.Folded)
    (hdom : angleMeasure b ≤ angleMeasure b₀) (he : Budget s u T K)
    (ha : 0 ≤ A) (hi : ∀ v, profile s (u 0) v ≤ A) (hm : weightedMass s (u 0) ≤ A)
    (ht : exp (fixedGrowth b₀ γ s K * T) * A < K) :
    (∀ v, profile s (u T) v < K) ∧ weightedMass s (u T) < K := by
  obtain ⟨D,hD,hf⟩ := h.uniform_tail
  constructor
  · intro v
    refine lt_of_le_of_lt ?_ ht
    refine maximum_growth (u := fun t => profile s (u t)) h.profile_joint
      (fun _ hr => h.profile_derivative hr) (fun t hr w hw => ?_)
      (fixedGrowth_pos _ _ _ _).le ha hi hD hf (right_mem_Icc.mpr h.time) v
    have hr' := Ioc_subset_Icc_self hr
    obtain ⟨hk,hm'⟩ := he _ hr'
    exact (h.upper_contact hb hdom hr' (h.physical_cap hr' hk) hk hw).trans_lt
      ((mul_lt_mul_of_pos_left (fixedGrowth_height _ _ h.parameter.le hm')
        (h.profile_pos _ hr' w)).trans_eq (mul_comm _ _))
  refine lt_of_le_of_lt ?_ ((mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_lt ht)
  refine scalar_growth h.mass_continuous (fun _ hr => h.mass_derivative hr)
    (fun t hr => ?_) (right_mem_Icc.mpr h.time)
  have hr' := Ioo_subset_Icc_self hr
  obtain ⟨hk,hm'⟩ := he _ hr'
  have hn : 0 ≤ weightedMass s (u t) :=
    integral_nonneg fun v => (h.profile_pos _ hr' v).le
  exact (h.mass_bound hb hdom hr' hk).trans ((mul_le_mul_of_nonneg_left
    (fixedGrowth_mass _ _ h.parameter.le hm') hn).trans_eq (mul_comm _ _))

end Regularized
end Appendix

end FengWangKac.Boltzmann

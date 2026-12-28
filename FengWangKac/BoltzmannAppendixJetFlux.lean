import FengWangKac.BoltzmannAppendixJetWeight

/-! # Uniform control of the weighted trilinear operator for finite angular measures -/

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

theorem cap_flux (hp : FactorBounds P a Λ) (hf : Cap f K R) (hg : Cap g M R)
    (v : Velocity) (s : ℝ) (x : Spin) :
    |spinFlux P f g v s x| ≤ (32 * Λ * K * M * shield R v) * spinMajor a v x := by
  have ht := hp.pos
  have hk := hf.nonneg
  have hm := hg.nonneg
  have hs := shield_nonneg hf.radius v
  have he := veil_pos a (partner v x)
  have hv : Λ * veil a (partner v x) ≤ Λ * spinMajor a v x := by
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he.le (spinWeight_one x)) ht.le
  have h (y z : Velocity) (hc : energy (y,z) = energy (v,partner v x)) :
      |P (partner v x) * f y * g z| ≤ Λ * spinMajor a v x * (16*K*M*shield R v) := by
    rw [mul_assoc,abs_mul]
    exact mul_le_mul ((hp.bound _).trans hv) (cap_product hf hg hc) (abs_nonneg _)
      ((abs_nonneg _).trans ((hp.bound _).trans hv))
  exact (abs_sub _ _).trans ((add_le_add (h _ _ (kick_energy v s x)) (h v _ rfl)).trans_eq
    (by ring))

def fluxPrice (ρ : Measure ℝ) (γ a Λ : ℝ) :=
  32 * Λ * (ρ.real univ * veilCost a γ)

theorem fluxPrice_nonneg (ρ : Measure ℝ) (γ a : ℝ) (hp : 0 ≤ Λ) :
    0 ≤ fluxPrice ρ γ a Λ :=
  mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg (veilCost_nonneg _ _))

theorem commonSup (hf : SupBound f K) (hk : K ≤ M) : SupBound f M :=
  ⟨hf.continuous,fun v => (hf.bound v).trans hk⟩

variable [IsFiniteMeasure ρ]

theorem cap_trilinear (hγ : VerySoft γ) (hp : FactorBounds P a Λ) (hf : Cap f K R)
    (hg : Cap g M R) : Cap (trilinear ρ γ P f g) (fluxPrice ρ γ a Λ * K * M) R := by
  have ht := hp.pos
  have hk := hf.nonneg
  have hm := hg.nonneg
  have hc := fluxPrice_nonneg ρ γ a ht.le
  refine ⟨trilinear_continuous hγ hp (commonSup hf.sup (le_max_left K M))
    (commonSup hg.sup (le_max_right K M)),by positivity,hf.radius,fun v => ?_⟩
  have hs := shield_nonneg hf.radius v
  have hx := (spinMajor_expected_prod hγ hp.temperature v ρ).scale
    (show 0 ≤ 32 * Λ * K * M * shield R v by positivity)
  have hd := flux_continuous hp.smooth.continuous hf.continuous hg.continuous
  refine (hx.control (hd.measurable.comp (measurable_const.prodMk measurable_swap))
    (fun z => cap_flux hp hf hg v z.2 z.1)).2.trans_eq ?_
  unfold fluxPrice
  ring

end Regularized
end Appendix

end FengWangKac.Boltzmann

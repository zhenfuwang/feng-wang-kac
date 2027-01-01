import FengWangKac.BoltzmannApproxHeightDelay
import FengWangKac.BoltzmannHSUoUniform
import FengWangKac.BoltzmannTailRegularityLate

/-! # Uniform smoothing for windows close in total variation to bounded densities -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ApproximationHeight
open Partial Fisher.LocalCap ApproximationCaps

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {K' : ℝ}

theorem window (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ ε > (0:ℝ), ∃ M > (0:ℝ), ∀ i, share S i ∈ Ioc (0:ℝ) (1/2) →
      ∀ T ≥ d, (∀ t ∈ Icc (T-d) T, ApproximationCaps.Close (S.path i t) K ε) →
        ∀ v, S.path i T v ≤ M := by
  obtain ⟨ε,hε,P,hP,h⟩ := ApproximationCaps.loss_bound S hb hu hK (half_pos hd)
  obtain ⟨M,hM,hm⟩ := smooth S hb hu (half_pos hd) hP
  refine ⟨ε,hε,M,hM,fun i hi T ht hl => hm i T (by linarith) (fun s hs => ?_)⟩
  exact h i hi s (by linarith [hs.1]) fun t hy =>
    hl t ⟨by linarith only [hs.1,hy.1],hy.2.trans hs.2⟩

theorem segment (hu : ν₀ < 1) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : S.Limit φ u) (hZ : 0 < Z) (hτ : 0 ≤ τ) (hr : 0 < r)
    (he : ∀ t ∈ Icc τ T, ∀ᵐ v, u t v ≤ Z) :
    ∃ M > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (τ+r) T, ∀ v, S.path (φ n) t v ≤ M := by
  obtain ⟨ε,hε,M,hM,hw⟩ := window S hb hu hZ.le hr
  refine ⟨M,hM,?_⟩
  filter_upwards [h.strict.tendsto_atTop.eventually (shares S),
    uniform_distance h hε T] with n hn hd t ht
  refine hw _ hn t (by linarith [ht.1]) fun s hs => ?_
  have hy : τ ≤ s := by linarith only [ht.1,hs.1]
  have hy' := hs.2.trans ht.2
  exact ⟨_,h.density s (hτ.trans hy),he s ⟨hy,hy'⟩,hd s ⟨hτ.trans hy,hy'⟩⟩

theorem late (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ T > (0:ℝ), ∃ M > (0:ℝ), ∀ᶠ i in atTop, ∀ t ≥ T, ∀ v, S.path i t v ≤ M := by
  have hf := thermal_density S.heat (bulk f)
  have hg : Density (equilibriumDensity f) := ⟨(continuous_thermal _ _).measurable,
    fun v => (hf.pos v).le,hf.integrable,hf.mass⟩
  have hm : ∀ᵐ v, equilibriumDensity f v ≤ thermalScale (heat f) :=
    ae_of_all _ fun v => (le_abs_self _).trans (thermal_bound S.heat _ _)
  obtain ⟨ε,hε,M,hM,h⟩ := window S hb hu (thermalScale_pos S.heat).le zero_lt_one
  obtain ⟨T,hT,ht⟩ := S.relaxation hb (show 0 < ε^2/2 by positivity)
  obtain ⟨_,_,_,_,hth⟩ := thermal_stationary S.heat (bulk f)
  refine ⟨T+1,by positivity,M,hM,(shares S).mono fun i hi t hy =>
    h i hi t (by linarith) fun s hs => ?_⟩
  have hs' : T ≤ s := by linarith only [hy,hs.1]
  obtain ⟨_,_,_,_,_,hz⟩ := S.slice i (hT.le.trans hs')
  exact ⟨_,hg,hm,(LongTime.pinsker hz hth).trans
    ((Real.sqrt_le_iff).mpr ⟨hε.le,by unfold equilibriumDensity at ht; linarith only [ht i s hs']⟩)⟩

end ApproximationHeight
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannMassLeftTrade

/-! # A sublinear-scale test for the terminal cap bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem cutoff_exponent (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hj : -(γ+ν₀) < j) :
    ∃ E > (0:ℝ), ∀ K ≥ (1:ℝ),
      (∃ᶠ r in 𝓝[>] (0:ℝ), CapMass.Growth (u T) r (K*r^(-E)) j) → LocallyBounded u T := by
  have hv := hb.exponent.1
  have hk : -(γ+ν₀) ∈ Ico (2:ℝ) 3 := ⟨by linarith,by linarith [S.soft.1]⟩
  obtain ⟨w⟩ := Single.plan hk ⟨hv,by linarith [S.soft.1]⟩
  have hm := w.index_pos
  have ha : 0 < 1+w.index := by positivity
  have hd := sub_pos.mpr hj
  refine ⟨(j- -(γ+ν₀))/2/(1+w.index),by positivity,fun K hK h => ?_⟩
  exact (Single.trade_at w hl hb rfl hk.1 ht).mp
    (trade_of_growth (hl.density _ ht.le) (by linarith) hj (by positivity) hK
      (by rw [div_mul_cancel₀ _ ha.ne']; exact half_lt_self hd) h)

theorem factor_le (he : ∑ i ∈ Finset.range n, P₃ i ≤ E*n) :
    factorAt P₃ n ≤ (radius n)^(-E) := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans_eq ?_
  rw [mul_comm E,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast,radius,one_div,inv_pow,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),
    inv_inv]

theorem from_prefixes (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hj : -(γ+ν₀) < j) :
    ∃ E > (0:ℝ), ∀ P : ℕ → ℝ, (∃ᶠ n in atTop, ∑ i ∈ Finset.range n, P i ≤ E*n) →
      ∀ K ≥ (1:ℝ), (∀ n : ℕ, CapMass.Growth (u T) (radius n) (factorAt P n*K) j) →
        LocallyBounded u T := by
  obtain ⟨E,hE,hh⟩ := cutoff_exponent hl hb hc ht hj
  refine ⟨E,hE,fun P h K hK hg => hh K hK ?_⟩
  have ht' : Tendsto radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_limit,Eventually.of_forall radius_pos⟩
  by_contra hn
  rw [not_frequently] at hn
  obtain ⟨n,he,hn'⟩ := (h.and_eventually (ht'.eventually hn)).exists
  apply hn'
  intro r hr hs hu
  rw [mul_comm K]
  exact (hg n r hr hs hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (factor_le he) (by linarith)) (by positivity))

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity

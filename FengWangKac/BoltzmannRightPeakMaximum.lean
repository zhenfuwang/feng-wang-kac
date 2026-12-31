import FengWangKac.BoltzmannRightPeakFinite

/-! # Bound the nearly maximizing ratio using its positive mass threshold -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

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
variable {P₂ : Powers γ ν₀ A}

theorem minimum_mass (P₂ : Powers γ ν₀ A) (hK : 0 < K) (b : Angular) (f : Velocity → ℝ) :
    ∃ c > (0:ℝ), ∀ X > (0:ℝ), 1/4 < rate b f P₂*K*X^(P₂.q-A) → c < X := by
  have hr := rate_nn b f P₂
  have hp : 0 < P₂.q-A := sub_pos.mpr P₂.high
  let d := (1/4)/(rate b f P₂*K+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d^((P₂.q-A)⁻¹),by positivity,fun X hX hx => ?_⟩
  by_contra! hn
  have h := Real.rpow_le_rpow hX.le hn hp.le
  rw [Real.rpow_inv_rpow hd.le hp.ne'] at h
  apply hx.not_ge
  refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) h (by positivity)
    (by positivity)).trans_eq ?_
  exact mul_div_cancel₀ _ (by positivity)

theorem maximum (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : Witness u A s T ε Z₁) (hs : 0 ≤ s) (hT : s < T) (hm : Vanishing f u s T) :
    ∃ L, CapMass.Growth (u s) 0 L (2+P₂.p) := by
  obtain ⟨K,hK,hε,hε'⟩ := wait_factor small_pos ε A
  obtain ⟨c,hc,hc'⟩ := minimum_mass P₂ hK b f
  obtain ⟨d,hd,hh⟩ := hm c hc
  let B := max (2*threshold A s T K) (2*(duration A T s/d^P₂.p))
  refine growth (f := f) (B := B) P₂ hT (hf _ hs) (hl.density _ hs) ?_
  intro r hr w
  by_contra! hg
  obtain ⟨τ,hτ,R,hR,v,X,hx,he,_,hmax,hi⟩ := selection_max hl hf P₂ hb h hs hK hε hε' hr
    ⟨le_rfl,hT⟩ hr (lt_of_le_of_lt (le_max_left _ _) hg)
  have hw : d ≤ R := by
    by_contra! hR'
    apply (hc' X hx.1 hi).not_ge
    exact he.trans_le (hh R ⟨hR.1,hR'⟩ τ hτ v)
  have hc₀ := duration_pos hT A
  have hc₁ : ratio P₂ r T τ R X ≤ duration A T s/d^P₂.p :=
    div_le_div₀ hc₀.le ((mul_le_of_le_one_right (duration_pos hτ.2 A).le hx.2).trans
      (duration_mono P₂.pos hτ.2 hτ.1)) (by positivity)
      (Real.rpow_le_rpow hd.le (hw.trans (le_max_right _ _)) P₂.ppos.le)
  exact hg.not_ge ((hmax s ⟨le_rfl,hT⟩ r hr w).trans
    (le_max_of_le_right (mul_le_mul_of_nonneg_left hc₁ zero_le_two)))

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannRightPeakPersist

/-! # Uniform vanishing of the normalized mass from finite weak peak control -/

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

theorem Witness.shorter (h : Witness u A s T ε Z₁) (hT : T₀ ≤ T) :
    Witness u A s T₀ ε Z₁ := by
  have hi : Ioc s T₀ ⊆ Ioc s T := Ioc_subset_Ioc_right hT
  refine ⟨h.meas,h.pos,?_,ae_restrict_of_ae_restrict_of_subset hi h.height⟩
  intro L hL
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (inter_subset_inter_left _ hi)
    (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)) hL.le).trans
      (h.tail L hL)

theorem wait_factor (hc : 0 < c) (ε A : ℝ) :
    ∃ H > (0:ℝ), ε ≤ H ∧ ε < c^A*H := by
  obtain ⟨H,hH⟩ := exists_gt (max 0 (max ε (ε/c^A)))
  obtain ⟨hp,h⟩ := max_lt_iff.mp hH
  exact ⟨H,hp,(lt_of_le_of_lt (le_max_left _ _) h).le,(div_lt_iff₀' (by positivity)).mp
    (lt_of_le_of_lt (le_max_right _ _) h)⟩

def Vanishing (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) (s T : ℝ) :=
  ∀ c > 0, ∃ r₀ > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) r₀, ∀ t ∈ Ico s T, ∀ ξ : Velocity,
    massRatio f (u t) ξ r ≤ c

theorem vanishing (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (hb : PowerAngles b β ν₀ (π/2) l D) (P₂ : Powers γ ν₀ A)
    (hi : Action b γ u) (h : Witness u A s T ε Z₁) (hs : 0 ≤ s)
    (ht : s < T) (hT : T₀ < T) : Vanishing f u s T₀ := by
  intro c hc
  obtain ⟨H,hH,_,he⟩ := wait_factor (mul_pos small_pos hc) ε A
  obtain ⟨d,hd,hd'⟩ := radius_for P₂.pos hH (sub_pos.mpr hT)
  obtain ⟨R,hR,hR'⟩ := persist hl hf hb P₂ hi (hs.trans ht.le) hH (half_pos hc)
  refine ⟨min d R,lt_min hd hR,fun r hr t hy ξ => ?_⟩
  have hr' := lt_min_iff.mp hr.2
  have hw : t+H*r^A ≤ T := by
    linarith only [hy.2,hd' _ ⟨hr.1,hr'.1⟩]
  obtain ⟨τ,hτ,hu⟩ := h.select P₂.pos (mul_pos small_pos hc) hr.1 hH he hy.1 hw
  have ht₀ := hs.trans hy.1
  have hm := hR' r ⟨hr.1,hr'.2⟩ t τ ht₀ hτ.1.le (hτ.2.trans hw)
    (by linarith only [hτ.2]) ξ
  rw [show small*c/r = small/(r/c) by field_simp] at hu
  have hq := sample (hl.density _ (ht₀.trans hτ.1.le)) hr.1 hc hu ξ
  have hv := unit_pos f
  have hr₁ := hr.1
  change _ / _ ≤ _
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ c*r^2 := hm.trans (by nlinarith only [hq,mul_nonneg hc.le (sq_nonneg r)])
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg r) (unit_one _)) hc.le

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity

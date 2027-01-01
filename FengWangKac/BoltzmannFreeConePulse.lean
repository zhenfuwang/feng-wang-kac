import FengWangKac.BoltzmannFreeConeChange

/-! # A persistence interval for any high cap mass -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace FreeCone
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

/-- Times when some unweighted velocity ball exceeds the indicated mass. -/
def levels (u : ℝ → Velocity → ℝ) (T H ν₀ r A : ℝ) :=
  {t ∈ Ioo (T-H*r^ν₀) T | ∃ x : Velocity, A < ∫ v in closedBall x r, u t v}

/-- Only sustained exceedances count. The maximizing center can change in time. -/
def Quiet (u : ℝ → Velocity → ℝ) (T H ν₀ κ r δ : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∀ s t : ℝ, s < t →
    Ioo s t ⊆ levels u T H ν₀ r A → A*(t-s) ≤ δ*r^(κ+ν₀)

theorem quiet_of_weak
    (h : ∀ A > (0:ℝ), A*volume.real (levels u T H ν₀ r A) ≤ δ*r^(κ+ν₀)) :
    Quiet u T H ν₀ κ r δ := by
  intro A hA s t hst hh
  have h₀ := measureReal_mono (μ := volume) hh
    (measure_ne_top_of_subset (fun _ h' => h'.1) measure_Ioo_lt_top.ne)
  rw [Real.volume_real_Ioo_of_le hst.le] at h₀
  exact (mul_le_mul_of_nonneg_left h₀ hA.le).trans (h A hA)

theorem pulse (hl : S.Limit φ u) (hr : 0 < r) (hu : r ≤ 1) (hη : 0 < η)
    (hd : 0 < d) (hW : 1 ≤ W) (hC : 0 < C) (hc : d*C ≤ η/2)
    (hT : H*r^ν₀ ≤ T) (h₀ : H₀ ≤ H) (hd' : H/2+d ≤ H₀)
    (ht : t ∈ Icc (T-H/2*r^ν₀) T)
    (hq : Quiet u T H ν₀ κ r (η*d/4))
    (h : ∀ s ∈ Icc (T-H₀*r^ν₀) t, CapMass.path u r t - CapMass.path u r s ≤
      (t-s)*(C*W^2*r^κ/r^ν₀)) :
    CapMass.path u r t ≤ η*W*r^κ := by
  have hw := zero_lt_one.trans_le hW
  let A := η*W*r^κ/2
  let s := t-d*r^ν₀/W
  have hA : 0 < A := by unfold A; positivity
  have hst : s < t := sub_lt_self _ (by positivity)
  have hs : T-H₀*r^ν₀ ≤ s := by
    have hn := div_le_self (show 0 ≤ d*r^ν₀ by positivity) hW
    unfold s
    linarith only [ht.1,hn,mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ r^ν₀)]
  have hs' : T-H*r^ν₀ ≤ s :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h₀ (by positivity)) _).trans hs
  by_contra! h'
  have hh : Ioo s t ⊆ levels u T H ν₀ r A := by
    intro z hz
    have hz₀ := (sub_nonneg.mpr hT).trans (hs'.trans hz.1.le)
    obtain ⟨x,hx⟩ := exists_peak hl hz₀ hr hu
    refine ⟨⟨hs'.trans_lt hz.1,hz.2.trans_le ht.2⟩,x,lt_of_lt_of_le ?_
      (sample_ball (hl.density _ hz₀) hr x)⟩
    rw [← hx.eq]
    have hi := (h z ⟨hs.trans hz.1.le,hz.2.le⟩).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hz.1.le _) (by positivity))
    have he : (t-s)*(C*W^2*r^κ/r^ν₀) = d*C*(W*r^κ) := by
      unfold s
      rw [sub_sub_cancel]
      field_simp
    rw [he] at hi
    change A < CapMass.path u r z
    unfold A
    linarith only [hi,h',mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ W*r^κ)]
  have hl' := hq A hA s t hst hh
  have he : A*(t-s) = η*d/2*r^(κ+ν₀) := by
    unfold A s
    rw [sub_sub_cancel,Real.rpow_add hr]
    field_simp
  rw [he] at hl'
  exact hl'.not_gt (mul_lt_mul_of_pos_right (by nlinarith) (by positivity))

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

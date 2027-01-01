import FengWangKac.BoltzmannFreeConeAttenuation
import FengWangKac.BoltzmannAngularWindowEntry

/-! # Coarse growth on the whole angular time cone -/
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
namespace AngularWindow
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
variable {w₀ : Tuning κ ν₀} {D₁ η₁ ℓ₁ σ₃ ρ₄ ρ₅ : ℝ}

structure Cone (u : ℝ → Velocity → ℝ) (T D₁ ν₀ κ a B : ℝ) : Prop where
  length : 0 < D₁
  radius : a ∈ Ioc (0:ℝ) 1
  size : 1 ≤ B
  past : ∀ r ∈ Ioc (0:ℝ) a, D₁*r^ν₀ ≤ T
  growth : ∀ r ∈ Ioc (0:ℝ) a, ∀ t ∈ Icc (T-D₁*r^ν₀) T,
    CapMass.Growth (u t) r B κ

theorem make (hl : S.Limit φ u) (hT : 0 < T) (hD : 0 < D₁) (hν : 0 < ν₀) (hk : 0 < κ)
    (h : FreeCone.Caps u T D₁ ν₀ κ M) : ∃ a B, Cone u T D₁ ν₀ κ a B := by
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) 1 ∧ D₁*r^ν₀ ≤ T ∧
      ∀ t ∈ Icc (T-D₁*r^ν₀) T, CapMass.path u r t ≤ M*r^κ from
        Eventually.and (Ioc_mem_nhdsGT one_pos) ((small_cost hν hT D₁).and h))
  change 0 < a at ha
  have ha' := (hh (right_mem_Ioc.mpr ha)).1
  let B := max (max 1 M) (a^κ)⁻¹
  have h₁ : max 1 M ≤ B := le_max_left _ _
  refine ⟨a,B,hD,ha',(le_max_left _ _).trans h₁,fun r hr => (hh hr).2.1,?_⟩
  intro r hr t ht s hs hr' hs'
  rcases le_total s a with h₂ | h₂
  · have ht' := (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.1.le hr' hν.le) hD.le) T).trans ht.1
    exact ((hh (show s ∈ Ioc (0:ℝ) a from ⟨hs,h₂⟩)).2.2 t ⟨ht',ht.2⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₁) (by positivity))
  have ht' := (sub_nonneg.mpr (hh hr).2.1).trans ht.1
  refine (path_le hl hs hs' ht').trans ?_
  exact (inv_mul_cancel₀ (by positivity : a^κ ≠ 0)).symm.trans_le
    (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow ha.le h₂ hk.le)
      (by positivity) (zero_le_one.trans ((le_max_left _ _).trans h₁)))

theorem lookback (hc : Cone u T D₁ ν₀ κ a B)
    (hr : 0 < r) (ht : t ∈ Icc (T-D₁*r^ν₀) T)
    (hR : 0 < R) (h₁ : R*r ≤ a) (h₂ : 2 ≤ R^ν₀) :
    ∃ s ∈ Icc (0:ℝ) t, t-s = D₁/2*(R*r)^ν₀ ∧
      Icc s t ⊆ Icc (T-D₁*(R*r)^ν₀) T := by
  have hD := hc.length
  let s := t-D₁/2*(R*r)^ν₀
  have hs : T-D₁*(R*r)^ν₀ ≤ s := by
    unfold s
    rw [Real.mul_rpow hR.le hr.le]
    linarith only [ht.1,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ D₁*r^ν₀)]
  exact ⟨s,⟨(sub_nonneg.mpr (hc.past _ ⟨mul_pos hR hr,h₁⟩)).trans hs,
    sub_le_self _ (by positivity)⟩,sub_sub_cancel _ _,Icc_subset_Icc hs ht.2⟩

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

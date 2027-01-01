import FengWangKac.BoltzmannAngularWindowRegular

/-! # A velocity-unweighted angular criterion in weak time L¹ -/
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

open Partial

/-- Vanishing weak time L¹ norm of the largest ball mass at each fixed radius. -/
def Weak (u : ℝ → Velocity → ℝ) (T H ν₀ κ : ℝ) :=
  ∀ δ > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ A > (0:ℝ),
    A*volume.real (levels u T H ν₀ r A) ≤ δ*r^(κ+ν₀)

/-- A relaxation that tests only individual time intervals. -/
def Sustained (u : ℝ → Velocity → ℝ) (T H ν₀ κ : ℝ) :=
  ∀ δ > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), Quiet u T H ν₀ κ r δ

theorem Weak.sustained (h : Weak u T H ν₀ κ) : Sustained u T H ν₀ κ := by
  intro δ hδ
  filter_upwards [h δ hδ] with r hr
  exact quiet_of_weak hr


theorem necessary (hl : S.Limit φ u) (hn : 0 < ν₀) (hk : κ < 3)
    (hT : 0 < T) (hH : 0 < H) (h : LocallyBounded u T) : Weak u T H ν₀ κ := by
  intro δ hδ
  let ε := δ/(128*H)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [AngularWindow.from_regular hl hn hk hT h H ε hε,small_cost hn hT H,
    self_mem_nhdsWithin] with r hr hh hp
  intro A hA
  have hr' := mem_Ioi.mp hp
  rcases (levels u T H ν₀ r A).eq_empty_or_nonempty with he|⟨t,ht,x,hx⟩
  · rw [he,measureReal_empty,mul_zero]
    positivity
  have hf := hl.density _ ((sub_nonneg.mpr hh).trans ht.1.le)
  have ha : A ≤ 128*(ε*r^κ) := hx.le.trans ((peak_ball hf hr' x).trans
    (mul_le_mul_of_nonneg_left (hr t (Ioo_subset_Icc_self ht)) (by norm_num)))
  have hm := measureReal_mono (μ := volume) (show levels u T H ν₀ r A ⊆ Ioo (T-H*r^ν₀) T
    from fun _ h' => h'.1) measure_Ioo_lt_top.ne
  rw [Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),sub_sub_cancel] at hm
  refine (mul_le_mul ha hm measureReal_nonneg (by positivity)).trans_eq ?_
  rw [Real.rpow_add hr']
  unfold ε
  field_simp

theorem sustained_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) (hH : 0 < H) :
    Sustained u T H ν₀ (-γ-ν₀) ↔ LocallyBounded u T := by
  constructor
  · intro h
    refine AngularWindow.of_caps hl hb hc hT (half_pos hH) ?_
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := attenuation hl hb (by linarith only [hc,S.soft.1])
      (show -γ-ν₀ = -(γ+ν₀) by ring) (by linarith) hH hε
    exact hh _ hT (h δ hδ)
  intro h
  exact (necessary hl hb.exponent.1 (by linarith only [S.soft.1,hb.exponent.1]) hT hH h).sustained

theorem weak_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hT : 0 < T) (hH : 0 < H) :
    Weak u T H ν₀ (-γ-ν₀) ↔ LocallyBounded u T :=
  ⟨fun h => (sustained_iff hl hb hc hT hH).mp h.sustained,
    necessary hl hb.exponent.1 (by linarith only [S.soft.1,hb.exponent.1]) hT hH⟩

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

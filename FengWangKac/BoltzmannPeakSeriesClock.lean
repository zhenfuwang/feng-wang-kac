import FengWangKac.BoltzmannPeakSeriesPropagation

/-! # The time interval before a terminal slice determined by one truncated potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

def windowLevel (B r κ : ℝ) := B*r^(κ-3)

theorem windowLevel_pos (hB : 0 < B) (hr : 0 < r) (κ : ℝ) :
    0 < windowLevel B r κ := mul_pos hB (Real.rpow_pos_of_pos hr _)

def lossFactor (γ : ℝ) := 2*Morrey.price γ + factor

theorem lossFactor_pos (γ : ℝ) : 0 < lossFactor γ :=
  add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (Morrey.price_nonneg _)) factor_pos

theorem loss_bound (hf : Density f) (hγ : VerySoft γ) (hν : 0 < ν₀)
    (he : κ = -(γ+ν₀)) (hk : 0 < κ) (hr : 0 < r) (hB : 0 < B)
    (hh : Budget f r κ (factor*B)) :
    CappedLoss.Bound f γ (2*windowLevel B r κ) (lossFactor γ*B*r^(-ν₀)) := by
  have hm := windowLevel_pos hB hr κ
  have hx := from_budget hf hγ hν he hk hr (show 0 < 2*windowLevel B r κ by positivity) hh
  have eq : r^(κ-3)*r^γ*r^3 = r^(-ν₀) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr,← Real.rpow_add hr]
    norm_num
    congr 1
    linarith
  intro x
  refine (hx x).trans (le_of_eq ?_)
  unfold lossFactor windowLevel
  linear_combination 2*B*Morrey.price γ*eq

def duration (c ν B r : ℝ) := c*r^ν/B

theorem duration_pos (hc : 0 < c) (hB : 0 < B) (hr : 0 < r) (ν : ℝ) :
    0 < duration c ν B r := by unfold duration; positivity

def Propagation (u : ℝ → Velocity → ℝ) (κ ν c : ℝ) : Prop :=
  ∀ ⦃s T r B : ℝ⦄, 0 ≤ s → s ≤ T → 0 < r → 1 ≤ B → Budget (u T) r κ B →
    T-s ≤ duration c ν B r → (∀ᵐ v, u s v ≤ windowLevel B r κ) →
      ∀ t ∈ Icc s T, ∀ᵐ v, u t v ≤ 2*windowLevel B r κ

theorem propagate (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 < κ) :
    ∃ c > (0:ℝ), Propagation u κ ν₀ c := by
  obtain ⟨c,hc,hh⟩ := backward_constant hl hb he hk
  have hp := lossFactor_pos γ
  have hβ := b.second_pos
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let d := log 2/2/(2*b.betaTwo*lossFactor γ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro s T r B hs ht hr hB hu hτ ha
  have hB' := one_pos.trans_le hB
  have hτ' := (le_div_iff₀ hB').mp hτ
  have hw := hh hs ht hr hB hu (hτ'.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Real.rpow_nonneg hr.le _)))
  let Z := fun _ : ℝ => lossFactor γ*B*r^(-ν₀)
  have hm := windowLevel_pos hB' hr κ
  have hz : CappedLoss.Majorant u γ (2*windowLevel B r κ) s T Z := by
    refine ⟨integrable_const _,ae_of_all _ (fun _ => by unfold Z; positivity),?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hy
    exact loss_bound (hl.density _ (hs.trans hy.1.le)) S.soft hb.exponent.1 he
      (by linarith) hr hB' (hw t (Ioc_subset_Icc_self hy))
  refine hz.propagate hl hs ht hm (by positivity) ha ?_
  unfold Z
  rw [mul_div_cancel_right₀ _ hm.ne',setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht]
  have h₀ := hτ'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr.le _))
  have h₁ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ 2*b.betaTwo*lossFactor γ*r^(-ν₀)
    by positivity)
  have eq : d*r^ν₀*(2*b.betaTwo*lossFactor γ*r^(-ν₀)) = log 2/2 := by
    rw [Real.rpow_neg hr.le]
    unfold d
    field_simp
  linarith only [h₁,eq,hlog]

open Partial

theorem Propagation.obstruction (h : Propagation u κ ν₀ c)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2)
    (ht : T ∈ Partial.singular u) (hr : 0 < r) (hB : 1 ≤ B)
    (hh : Budget (u T) r κ B) (hs : s ∈ Icc (0:ℝ) T)
    (hτ : T-s ≤ duration c ν₀ B r) (hm : ∀ᵐ v, u s v ≤ M) :
    windowLevel B r κ < M := by
  by_contra! hn
  have hh' := h hs.1 hs.2 hr hB hh hτ (hm.mono fun _ hv => hv.trans hn) T
    (right_mem_Icc.mpr hs.2)
  exact ht.2 ((Superlevel.regular_height_iff hl hb hc.le ht.1).mpr
    ⟨_,mul_nonneg zero_le_two (windowLevel_pos (one_pos.trans_le hB) hr κ).le,hh'⟩)

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity

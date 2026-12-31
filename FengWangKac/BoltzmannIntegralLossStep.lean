import FengWangKac.BoltzmannIntegralLossContact

/-! # One moving-level iteration with constants independent of pointwise potential bounds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

def Stage (u : ℝ → Velocity → ℝ) (s T d M : ℝ) (p : ℕ) (H : ℝ → ℝ) (X : ℝ) :=
  ∀ y ∈ Icc (start s d X) T, tail (Superlevel.level M X * H y) (u y) ≤ 1/X^p

theorem impossible (h : Schedule b ν₀ l R 0 B d k p U L M)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hx : 1 ≤ X) (ha : 0 < a)
    (hc : Control g γ R K) (hw : Expected volume (Relaxation.weight p g) B)
    (hy : M/(2*X)*Superlevel.size a g ≤ 1/X^p)
    (htail : 1/(2*X)^p ≤ tail a g)
    (he : Expected (full b γ).law (leak a g) (2*(2/d*(X/X^p)))) : False := by
  have hL : 0 < L := by linarith only [h.narrow]
  have hx' := zero_lt_one.trans_le hx
  have hU : 1 ≤ U*X := one_le_mul_of_one_le_of_one_le h.wide hx
  have h' := he.trans (le_of_eq (show 2*(2/d*(X/X^p)) =
    (16*b.betaTwo*0+4/d)*(X/X^p) by ring))
  exact (h.large hx hb.lower_pos).not_ge (hc.band_lower hb ha (by positivity)
    (h.fits hx) (h.small hx hy) hU hw h' (by positivity)
    ((h.far_error hx).trans htail))

theorem step (h : Schedule b ν₀ l R 0 B d k p U L M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hr : Ramp b γ u s T H)
    (hc : ∀ y ≥ 0, ∀ K ≥ 0, Bound (u y) γ K → Control (u y) γ R K)
    (hw : ∀ y ≥ 0, Expected volume (Relaxation.weight p (u y)) B)
    (hx : 1 ≤ X) (h₀ : Stage u s T d M p H X) :
    Stage u s T d M p H (2*X) := by
  intro y hy
  have hx' := zero_lt_one.trans_le hx
  have hM := h.base_pos
  have h₁ := level_mem hM hx
  have h₂ := level_mem hM (show 1 ≤ 2*X by linarith)
  have hd := h.time
  have hs' := start_lower (s := s) hd hx
  have hs₀ := hs.trans hs'
  have hy' := hy.1
  rw [start_next hx] at hy'
  have hz := show start s d X ≤ y by linarith only [hy',show 0 < d/(2*X) by positivity]
  have ha : Superlevel.level M X < Superlevel.level M (2*X) := sub_pos.mp (by rw [level_next hx]; positivity)
  have hp := hr.positive (show start s d X ∈ Icc s T from ⟨hs',hz.trans hy.2⟩)
  have hh : tail (Superlevel.level M (2*X)*H (start s d X)) (u (start s d X)) ≤
      2/d*(X/X^p)*(y-start s d X) := by
    refine (tail_mono (hl.density _ hs₀) (mul_pos h₁.1 hp)
      (mul_le_mul_of_nonneg_right ha.le hp.le)).trans
      ((h₀ _ (left_mem_Icc.mpr (hz.trans hy.2))).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_left (show d/(2*X) ≤ y-start s d X by
      linarith only [hy']) (by positivity : 0 ≤ 2/d*(X/X^p)))
    exact le_of_eq (by field_simp)
  by_contra! he
  obtain ⟨t,ht,hh',K,hK,hb',hg⟩ := (hr.restrict hs' hy.2).descent hl hs₀ hz h₂.1
    (by positivity) (by positivity) hh he
  have ht₁ := hs₀.trans ht.1.le
  have ht₂ := ht.2.trans hy.2
  have ht' : t ∈ Icc s T := ⟨hs'.trans ht.1.le,ht₂⟩
  have hv := hr.positive ht'
  have hsize := (lag (hl.density _ ht₁) (mul_pos h₁.1 hv)
    (mul_lt_mul_of_pos_right ha hv)).trans (h₀ t ⟨ht.1.le,ht₂⟩)
  rw [← sub_mul,level_next hx] at hsize
  exact impossible h hb hx (mul_pos h₂.1 hv) (hc t ht₁ K hK hb') (hw t ht₁)
    ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ M/(2*X))
      (hr.range t ht').1) (size_nn _ _)).trans hsize) hh' hg

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannSuperlevelCharge

/-! # One step of the superlevel iteration after a positive waiting time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}

def level (M X : ℝ) := 2*M - M/X
def start (s d X : ℝ) := s+d - d/X

theorem start_lower (hd : 0 < d) (hx : 1 ≤ X) : s ≤ start s d X := by
  unfold start
  linarith only [div_le_self hd.le hx]

theorem level_mem (hM : 0 < M) (hx : 1 ≤ X) : level M X ∈ Ioc (0:ℝ) (2*M) := by
  have hx' := zero_lt_one.trans_le hx
  unfold level
  exact ⟨by linarith only [hM,div_le_self hM.le hx], sub_le_self _ (by positivity)⟩

theorem start_next (hx : 1 ≤ X) (s d : ℝ) :
    start s d (2*X) = start s d X + d/(2*X) := by
  have hx' := zero_lt_one.trans_le hx
  unfold start
  field_simp
  ring

theorem level_next (hx : 1 ≤ X) (M : ℝ) :
    level M (2*X) - level M X = M/(2*X) := by
  have hx' := zero_lt_one.trans_le hx
  unfold level
  field_simp
  ring

def Stage (u : ℝ → Velocity → ℝ) (s T d M : ℝ) (p : ℕ) (X : ℝ) :=
  ∀ y ∈ Icc (start s d X) T, tail (level M X) (u y) ≤ 1/X^p

theorem Schedule.step (h : Schedule b ν₀ l R K B d k p U L M)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hc : ∀ y ∈ Icc s T, Control (u y) γ R K)
    (hw : ∀ y ≥ 0, Expected volume (Relaxation.weight p (u y)) B)
    (hx : 1 ≤ X) (h₀ : Stage u s T d M p X) :
    Stage u s T d M p (2*X) := by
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
  have ha : level M X < level M (2*X) := sub_pos.mp (by rw [level_next hx]; positivity)
  have hh : tail (level M (2*X)) (u (start s d X)) ≤ 2/d*(X/X^p) * (y-start s d X) := by
    refine (tail_mono (hl.density _ hs₀) h₁.1 ha.le).trans
      ((h₀ _ (left_mem_Icc.mpr (hz.trans hy.2))).trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_left (show d/(2*X) ≤ y-start s d X by
      linarith only [hy']) (by positivity : 0 ≤ 2/d*(X/X^p)))
    exact le_of_eq (by field_simp)
  by_contra! he
  obtain ⟨t,ht,hh',hg⟩ := descent hl hs₀ hz h₂.1 (by positivity) (by positivity) hh he
  have ht₁ := hs₀.trans ht.1.le
  have ht₂ := ht.2.trans hy.2
  have hsize := (lag (hl.density _ ht₁) h₁.1 ha).trans (h₀ t ⟨ht.1.le,ht₂⟩)
  rw [level_next hx] at hsize
  exact (h.drop hl hb hx h₂.1 h₂.2 ht₁ (hc t ⟨hs'.trans ht.1.le,ht₂⟩)
    (hw t ht₁) hsize hh').not_ge hg

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannHSUjRobust
import FengWangKac.BoltzmannHSLlNear

/-! # From distance to relative entropy for laws of different temperatures -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

theorem scalar_mismatch {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : |log y| ≤ z) (hδ : 0 ≤ δ) :
    2*δ*(x*log (x/y)) ≤ |x-y| + δ^2*(3*(x+x^3+z^2*x)) := by
  rcases le_total y x with he|he
  · have hi := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
    rw [sub_mul (x/y),div_mul_cancel₀ _ hy.ne'] at hi
    have hj : log (x/y) ≤ x+z := by
      rw [log_div hx.ne' hy.ne',sub_eq_add_neg]
      exact add_le_add ((log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one))
        ((neg_le_abs _).trans hz)
    have hl : x*log (x/y) ≤ (x-y)*(1+x+z) := by
      linarith only [hi,mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr he)]
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*δ)).trans
      ((LongTime.multiplication (sub_nonneg.mpr he) (sub_le_self x hy.le)).trans ?_)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hh : (1+x+z)^2 ≤ 3*(1+x^2+z^2) := by
      linarith only [sq_nonneg (x-z),sq_nonneg (x-1),sq_nonneg (z-1)]
    linarith only [mul_le_mul_of_nonneg_left hh hx.le]
  have hn := log_nonpos (div_nonneg hx.le hy.le) ((div_le_one hy).mpr he)
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos hx.le hn)).trans (by positivity)

def cost (c C a A B K : ℝ) : ℝ :=
  max 1 (3*(1+B+(logProfileBound (min c a) (max C A))^2*K))

theorem distance_with_mismatch (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hb : TwoGaussians f c C a A) (hu : TwoGaussians g c' C' a' A')
    (hB : Expected volume (fun v => f v^3) B)
    (hK : Expected volume (Relaxation.weight 4 f) K) (hδ : 0 ≤ δ) :
    2*δ*velocityEntropy f g ≤ velocityL1 f g + δ^2*cost c' C' a' A' B K := by
  let R := logProfileBound (min c' a') (max C' A')
  have hi : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have hl : Expected volume (fun v => |f v - g v|) (velocityL1 f g) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have hx := hl.add (((((hi.add hB).add (hK.scale (sq_nonneg R))).scale
    (by norm_num : (0:ℝ) ≤ 3)).trans (le_max_right 1 _)).scale (sq_nonneg δ))
  have hp := (LongTime.common hg hu).abs_log_le (lt_min hu.lower_pos hu.decay)
    (lt_max_of_lt_left hu.upper_pos)
  rw [velocityEntropy,← integral_const_mul]
  refine (integral_mono_ae ((LongTime.entropy_int hf hb hg hu).const_mul _)
    hx.integrable ?_).trans hx.le
  filter_upwards [hp] with v hv
  have hs := scalar_mismatch (hf.pos v) (hg.pos v) hv hδ
  dsimp only [Relaxation.weight,R]
  exact hs.trans_eq (by ring)

theorem entropy_window (hg : PositiveDensity g) (hu : TwoGaussians g c' C' a' A')
    (B K : ℝ) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ ⦃c C a A : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      PositiveDensity f → TwoGaussians f c C a A →
      Expected volume (fun v => f v^3) B → Expected volume (Relaxation.weight 4 f) K →
      velocityL1 f g ≤ δ → velocityEntropy f g ≤ η := by
  let H := cost c' C' a' A' B K
  have hH : 0 < H := lt_max_of_lt_left zero_lt_one
  refine ⟨η^2/H,by positivity,?_⟩
  intro c C a A f hf hb hB hK hh
  have he := distance_with_mismatch hf hg hb hu hB hK (div_pos hη hH).le
  change 2*(η/H)*velocityEntropy f g ≤ velocityL1 f g + (η/H)^2*H at he
  field_simp at he hh
  exact le_of_mul_le_mul_left (by linarith only [hh,he] :
    η*velocityEntropy f g ≤ η*η) hη

end Late
end Continuation
end FengWangKac.Boltzmann

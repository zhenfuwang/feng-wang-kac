import FengWangKac.BoltzmannAppendixSlope

/-! # Uniform initial estimates and convergence of the positive approximations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

def approximation (f : Velocity → ℝ) (s δ : ℝ) := mix δ f (tailDensity s)

def initialCost (L : ℝ) := max (max L 26) (max (L+L^2) (26+26^2) + (max L 26)^2)

theorem initial_datum (hf : Datum f C a L) (hs : s ∈ Ioc (0:ℝ) 1) (ha : s ≤ a)
    (he : δ ∈ Icc (0:ℝ) (1/2)) :
    Datum (approximation f s δ) (max C (tailScale 1)) s (initialCost L) := by
  have h := hf.mix (tail_datum hs) (δ := δ) ⟨he.1,by linarith [he.2]⟩
  rw [min_eq_right ha] at h
  exact h

theorem initial_slice (hf : Datum f C a L) (hs : s ∈ Ioc (0:ℝ) 1) (ha : s ≤ a)
    (he : δ ∈ Icc (0:ℝ) (1/2)) (hb : TwoGaussians f c C a A) :
    LogSlice (approximation f s δ) (c/2) (max C (tailScale 1)) s A (initialCost L) := by
  have h := initial_datum hf hs ha he
  exact ⟨h.density,⟨half_pos hb.lower_pos,h.amplitude,hs.1,hb.exponent,
    mix_lower hb (tail_density hs.1.le) he,h.upper⟩,h.control⟩

theorem mix_error (hf : PositiveDensity f) (hg : PositiveDensity g) (he : 0 ≤ δ)
    (v : Velocity) : |mix δ f g v - f v| ≤ δ*(f v+g v) := by
  rw [show mix δ f g v - f v = δ*(g v-f v) by unfold mix; ring,abs_mul,abs_of_nonneg he]
  apply mul_le_mul_of_nonneg_left _ he
  exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (hf.pos v),abs_of_pos (hg.pos v),add_comm])

theorem approximation_l1 (hf : PositiveDensity f) (hs : 0 ≤ s) (he : δ ∈ Icc (0:ℝ) 1) :
    velocityL1 (approximation f s δ) f ≤ 2*δ := by
  have hg := tail_density hs
  have hi := (mix_density hf hg he).integrable
  refine (integral_mono (hi.sub hf.integrable).abs
    ((hf.integrable.add hg.integrable).const_mul δ) (mix_error hf hg he.1)).trans_eq ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add hf.integrable hg.integrable,
    hf.mass,hg.mass]
  ring

theorem bell_cap (hc : 0 ≤ C) (ha : 0 ≤ a) (v : Velocity) : bell C a v ≤ C :=
  mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)))

theorem approximation_uniform (hf : Datum f C a L) (hs : s ∈ Icc (0:ℝ) 1) (he : 0 ≤ δ)
    (v : Velocity) : |approximation f s δ v - f v| ≤ δ*(C+tailScale 1) :=
  (mix_error hf.density (tail_density hs.1) he v).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((hf.upper v).trans (bell_cap hf.amplitude.le hf.decay.le _))
      ((tail_upper hs v).trans (bell_cap (tailScale_pos zero_le_one).le hs.1 _))) he)

end Appendix

end FengWangKac.Boltzmann

import FengWangKac.BoltzmannTailYoung

/-! # Integrating the tail entropy test under the reference pair -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}

theorem Profile.tail_nonneg (h : Profile F hf g₁ g₂) (hg : TwoGaussians f c C a A)
    (s : ℝ) (p : Pair) : 0 ≤ tailTest s c C a A g₁ g₂ p :=
  mul_nonneg (largeMultiplier_pos hg.decay hg.exponent c C).le
    (add_nonneg (add_nonneg (add_nonneg (ell_nonneg (h.na _) zero_lt_one)
      (ell_nonneg (h.na _) zero_lt_one)) (ell_nonneg (h.nb _) zero_lt_one))
      (mul_nonneg (by norm_num) (largeTail_pos _ _ _).le))

theorem largeTail_expected (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (s : ℝ) :
    Expected (pairReference hf) (largeTail s a)
      (exp (-(a/4)*s) * linearMoment C a ^ 2) := by
  have hi := hg.linear_moment hf
  have he : Expected (pairReference hf)
      (fun p => exp (a/2*linearEnergy p.1) * exp (a/2*linearEnergy p.2))
      (linearMoment C a ^ 2) := by
    refine ⟨hi.finite.mul_prod hi.finite,?_⟩
    rw [pairReference,integral_prod_mul (fun v => exp (a/2*linearEnergy v))
      (fun v => exp (a/2*linearEnergy v)),← sq]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hi.moment 2
  exact he.scale (exp_pos _).le

def tailCost (s c C a A : ℝ) (F : Configuration n → ℝ) (f : Velocity → ℝ) :=
  largeMultiplier c C a A * (blockD F f 1 + blockD F f 1 + blockD F f 2 +
    4 * (exp (-(a/4)*s) * linearMoment C a ^ 2))

theorem Profile.tail_cost (h : Profile F hf g₁ g₂) (hg : TwoGaussians f c C a A) (s : ℝ) :
    Expected (pairReference hf) (tailTest s c C a A g₁ g₂) (tailCost s c C a A F f) := by
  have h₁ : Expected (pairReference hf) (fun p => ell (g₁ p.1) 1) (blockD F f 1) := by
    refine ⟨h.one_cost.1.comp_fst (reference hf),?_⟩
    rw [pairReference,integral_fun_fst (fun v => ell (g₁ v) 1),h.one_cost.2]
    simp
  have h₂ : Expected (pairReference hf) (fun p => ell (g₁ p.2) 1) (blockD F f 1) := by
    refine ⟨h.one_cost.1.comp_snd (reference hf),?_⟩
    rw [pairReference,integral_fun_snd (fun v => ell (g₁ v) 1),h.one_cost.2]
    simp
  have h₃ : Expected (pairReference hf) (fun p => ell (g₂ p) 1) (blockD F f 2) :=
    ⟨h.pair_cost.1,h.pair_cost.2.le⟩
  have h₄ := (largeTail_expected hf hg s).scale (by norm_num : (0:ℝ) ≤ 4)
  exact (((h₁.add h₂).add h₃).add h₄).scale (largeMultiplier_pos hg.decay hg.exponent c C).le

def incomingFourth (s c C a A : ℝ) (g₁ : Velocity → ℝ) (g₂ : Pair → ℝ) (p : Pair) :=
  profileCost (1/4) g₁ g₂ p + tailTest s c C a A g₁ g₂ p

theorem Profile.incoming_fourth (h : Profile F hf g₁ g₂) (hg : TwoGaussians f c C a A)
    (hw : W.pair.Bounded K) (s : ℝ) :
    Expected W.pair.law
      (fun z => incomingMass f z * incomingFourth s c C a A g₁ g₂ (before z))
      (K * (incomingBound (1/4) F f + tailCost s c C a A F f)) := by
  have hi : Expected (pairReference hf) (profileCost (1/4) g₁ g₂) (incomingBound (1/4) F f) :=
    ⟨(h.incoming_cost _).1,(h.incoming_cost _).2⟩
  have hj := hi.add (h.tail_cost hg s)
  obtain ⟨hx,hy⟩ := frequency_test hw hf hj.integrable (fun p =>
    add_nonneg (h.cost_nonneg (by norm_num : (0:ℝ) < 1/4) (by norm_num) p) (h.tail_nonneg hg s p))
  exact ⟨hx,hy.trans (mul_le_mul_of_nonneg_left hj.le hw.nonneg)⟩

end FengWangKac.Boltzmann

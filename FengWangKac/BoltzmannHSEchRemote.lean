import FengWangKac.BoltzmannHSEchPoint

/-! # The far-velocity gain controlled by two unweighted square marginals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
theorem far_weight (hγ : VerySoft γ) (hr : 1 ≤ r) :
    r^γ * r^2 ≤ 1 ∧ r^γ * √r ≤ 1 ∧ r^γ * (1+r) ≤ 2 := by
  have h := zero_lt_one.trans_le hr
  have hp := Real.rpow_nonneg h.le γ
  have h₂ : r^γ * r^2 ≤ 1 := by
    rw [← Real.rpow_two,← Real.rpow_add h]
    exact Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith [hγ.2])
  have hs := Real.sqrt_le_left (sq_nonneg r) |>.mpr
    (le_trans (show r ≤ r^2 by nlinarith) (show r^2 ≤ (r^2)^2 by nlinarith [show 1 ≤ r^2 from one_le_pow₀ hr]))
  refine ⟨h₂,(mul_le_mul_of_nonneg_left hs hp).trans h₂,?_⟩
  linarith only [mul_le_mul_of_nonneg_left (by nlinarith : 1+r ≤ 2*r^2) hp,h₂]

theorem gain_young (hd : 0 ≤ d) (hs : d ≤ s) (x y : ℝ) :
    d^2*(x*y) ≤ √s * (d^3*x^2+y^2) := by
  have he : d^2*(x*y) = √d*((d*√d*x)*y) := by
    calc
      _ = d*(√d)^2*(x*y) := by rw [Real.sq_sqrt hd]; ring
      _ = _ := by ring
  have h : (d*√d*x)*y ≤ d^3*x^2+y^2 := by
    have he' : (d*√d*x)^2 = d^3*x^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hd]; ring
    nlinarith only [he',sq_nonneg (d*√d*x-y),sq_nonneg (d*√d*x+y)]
  exact he.trans_le ((mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hs) (by positivity)))

def harvest (g : Velocity → ℝ) (v : Velocity) (s : ℝ) (J : Spin) :=
  sin (s/2)^3*g (jolt v s J)^2 + g (mate v s J)^2

theorem harvest_nn (hs : FoldAngle s) (g : Velocity → ℝ) (v : Velocity) (J : Spin) :
    0 ≤ harvest g v s J := by have := sin_pos hs; unfold harvest; positivity

theorem high_jolt (hg : Patch g X M) (hx : ‖v‖ ≤ X) (hγ : VerySoft γ)
    (hr : 1 ≤ J.1) (hs : FoldAngle s) :
    J.1^γ * (|g (jolt v s J)-g v| * g (mate v s J)) ≤
      √s * (harvest g v s J + M * g (mate v s J)) := by
  have hJ := zero_lt_one.trans_le hr
  have hM := hg.pos
  have hp := hg.nonneg (mate v s J)
  have hq := hg.nonneg (jolt v s J)
  have hw := far_weight hγ hr
  rw [mul_add (√s)]
  rcases le_total ‖Boltzmann.kick s J‖ 1 with hk|hk
  · have he := hg.change (z := jolt v s J) hx (by simpa only [jolt,add_sub_cancel_left])
    rw [jolt,add_sub_cancel_left] at he
    have hh := he.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (short_kick hs hJ)) hM.le)
    rw [Real.sqrt_mul hs.1.le] at hh
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hp)
      (Real.rpow_nonneg hJ.le γ)).trans ?_
    calc
      _ = J.1^γ * √J.1 * (√s*(M*g (mate v s J))) := by ring
      _ ≤ √s*(M*g (mate v s J)) := mul_le_of_le_one_left (by positivity) hw.2.1
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sqrt_nonneg _) (harvest_nn hs _ _ _))
  let d := sin (s/2)
  have hd := sin_pos hs
  have hds : d ≤ s := (Real.sin_le (by linarith [hs.1] : 0 ≤ s/2)).trans (by linarith [hs.1])
  have hd₁ : d ≤ 1 := sin_le_one _
  rw [kick_norm,abs_of_pos hJ,abs_of_pos hd] at hk
  have hu : J.1^γ ≤ d^2 := by
    refine le_trans (le_mul_of_one_le_right (Real.rpow_nonneg hJ.le _)
      (show 1 ≤ (d*J.1)^2 from one_le_pow₀ hk)) ?_
    rw [mul_pow,mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) hw.1
  have hm := hg.bound hx (z := v) (by simp)
  have hd' : d^2 ≤ √s := by
    have he : 0 ≤ d := hd.le
    exact (show d^2 ≤ d by nlinarith).trans
      ((Real.le_sqrt he (by linarith : 0 ≤ s)).mpr (by nlinarith))
  have ha := (abs_sub _ _).trans (show |g (jolt v s J)| + |g v| ≤
      g (jolt v s J)+M by rw [abs_of_nonneg hq,abs_of_nonneg (hg.nonneg _)]; linarith)
  refine (mul_le_mul hu (mul_le_mul_of_nonneg_right ha hp) (by positivity)
    (sq_nonneg _)).trans ?_
  rw [add_mul,mul_add]
  exact add_le_add (gain_young hd.le hds _ _)
    (mul_le_mul_of_nonneg_right hd' (by positivity))

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

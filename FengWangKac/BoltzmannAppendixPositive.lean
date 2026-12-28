import FengWangKac.BoltzmannAppendixLossBound

/-! # Positivity preservation by an exponentially weighted minimum principle -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem exponential_derivative (c : ℝ) (hd : HasDerivWithinAt H d (Icc 0 T) t) :
    HasDerivWithinAt (fun r => exp (c*r) * H r) (exp (c*t) * (c*H t + d)) (Icc 0 T) t := by
  have he := (((hasDerivAt_id' t).const_mul c).exp.hasDerivWithinAt).mul hd
  convert he using 1
  ring

variable [IsFiniteMeasure ρ]

theorem Segment.nonnegative (h : Segment ρ γ a u T K L R) (hγ : VerySoft γ)
    (hp : MaxwellBounds a Λ) (hi : ∀ v, 0 ≤ u 0 v) (hs : s ∈ Icc (0:ℝ) T) (v : Velocity) :
    0 ≤ u s v := by
  by_contra! hv
  let B := 2*K*frequency ρ γ a Λ
  let c := -(B+1)
  have hk := h.amplitude
  have hb : 0 ≤ B := mul_nonneg (by positivity) (frequency_nonneg _ _ _ hp.base.pos.le)
  have hc : c ≤ 0 := neg_nonpos.mpr (by positivity)
  let g := fun t w => exp (c*t) * u t w
  have h₀ (w) : 0 ≤ g 0 w := mul_nonneg (exp_pos _).le (hi w)
  have hj : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    (show Continuous (fun z : ℝ × Velocity => exp (c*z.1)) by fun_prop).continuousOn.mul
      (h.joint hγ hp)
  have hf : FarNonnegative g T := by
    apply far_of_tail (mul_nonneg hk.le h.radius)
    intro t ht w
    have h₁ := (h.guard t ht).cap.tail_bound w
    have h₂ : exp (c*t) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc ht.1)
    apply (abs_le.mp _).1
    rw [show g t w = exp (c*t)*u t w from rfl,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans h₁
  obtain ⟨t,ht,w,hw,hm⟩ := negative_minimum hj h₀ hf hs
    (show g s v < 0 from mul_neg_of_pos_of_neg (exp_pos _) hv)
  have ht' : t ∈ Icc (0:ℝ) T := ⟨ht.1.le,ht.2⟩
  have hn : u t w < 0 := neg_of_mul_neg_right hw (exp_pos _).le
  have hmin (y) : u t w ≤ u t y := (mul_le_mul_iff_right₀ (exp_pos (c*t))).mp (hm t ht' y)
  have hl : B*u t w ≤ rhs ρ γ a (u t) (u t) w :=
    negative_rhs hγ hp (h.guard t ht').cap.sup hn.le hmin
  have hd := derivative_at_minimum ht.1 ht.2
    (exponential_derivative c (h.equation.value ht' w)) (fun _ hr => hm _ hr w)
  refine hd.not_gt (mul_pos (exp_pos _) ?_)
  unfold c
  linarith only [hl,hn]

end Regularized
end Appendix

end FengWangKac.Boltzmann

import FengWangKac.BoltzmannHSUmRecurrence
import FengWangKac.BoltzmannHSLlHeight

/-! # A shared damping height for angular perturbations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
open Damping

theorem shared_collision (ho : Dominates b b' Y)
    (h : Cuts K B R U) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun v => f v^3) B) (he : 2*(U/f v) ≤ π/2) :
    2*softQ b' γ f v ≤ 4*(f v*loss γ f v)*Y -
      (bandCost l U ν₀ * f v^ν₀) * (damping R * f v / bracket v ^ (-γ)) := by
  have hu := h.angular
  have hv := hf.density.pos v
  have hd := damping_pos h.radius
  have hx := bracket_pos v
  have hh := Partial.collision ho hb hγ hf (div_pos hu hv) he (by positivity :
    0 ≤ damping R * f v / bracket v ^ (-γ))
      (fun _ hs => Damping.drift_bound h hγ hs hf.density hf.continuous hm hk hB)
  have hi : bandCost l 1 ν₀ * (U/f v)^(-ν₀) = bandCost l U ν₀ * f v^ν₀ := by
    rw [bandCost,bandCost,mul_one,Real.div_rpow hu.le hv.le,Real.rpow_neg hv.le,
      div_inv_eq_mul,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu.le]
    ring
  rwa [hi] at hh

theorem uniform_height (h : Split γ₀ γ₁ n α) (hb : PowerAngles b β ν₀ (π/2) l D)
    (K B P U Z Y : ℝ) (hY : 0 < Y) :
    ∃ M > 0, U < M ∧ ∃ δ > 0,
      ∀ ⦃b' : Angular⦄ ⦃γ c C a A L : ℝ⦄ ⦃f g : Velocity → ℝ⦄ ⦃v : Velocity⦄, Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
        LogSlice f c C a A L → Expected volume (Relaxation.weight n f) P →
        Expected volume (Relaxation.weight 2 f) K → Expected volume (fun y => f y^3) B →
        Integrable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ Z) → velocityL1 f g ≤ δ →
        f v = M → (∀ y, f y ≤ M) → softQ b' γ f v < 0 := by
  obtain ⟨R,X,hc⟩ := cuts K B
  have hd := mul_pos (bandCost_pos hb.lower_pos hc.angular ν₀) (damping_pos hc.radius)
  have ht := ((tendsto_rpow_atTop hb.exponent.1).const_mul_atTop hd).eventually
    (eventually_gt_atTop (4 * Damping.allowance γ₁ P Z * Y))
  obtain ⟨M,hM,hu,hm,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop U).and ((eventually_gt_atTop (4*X/π)).and ht))).exists
  obtain ⟨δ,hδ,hnear⟩ := h.near hM P Z
  refine ⟨M,hM,hu,δ,hδ,?_⟩
  intro b' γ c C a A L f g v ho hγ he hf hp hk hB hg hnn hy hl hv hh
  have hlo := hnear hγ he hf.density hf.continuous hp hg hnn hy hh hl v
  have hx : 2*(X/f v) ≤ π/2 := by
    rw [hv,← mul_div_assoc,div_le_iff₀ hM]
    linarith only [(div_lt_iff₀ pi_pos).mp hm]
  have hq := shared_collision ho hc hγ hb hf (fun w => (hh w).trans_eq hv.symm) hk hB hx
  rw [hv] at hq
  have hl' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hM.le) hY.le
  have hn := mul_lt_mul_of_pos_left ht (div_pos hM (Real.rpow_pos_of_pos (bracket_pos v) (-γ)))
  simp only [div_eq_mul_inv] at hq hl' hn
  linarith only [hq,hl',hn]

end FengWangKac.Boltzmann.Continuation.Partial

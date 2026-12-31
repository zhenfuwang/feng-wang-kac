import FengWangKac.BoltzmannHSUjBalance

/-! # Uniform negative production at critical peaks with large velocity -/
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

theorem fast (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ+ν₀ = -2) (hα : 0 < α) (K B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ K' : ℝ, ∃ M > (0:ℝ), ∀ ⦃c C a A L⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B →
      Expected volume (Relaxation.weight n f) K' →
      ∀ v, (∀ w, f w ≤ f v) → M ≤ f v → (f v)^α ≤ bracket v →
        softQ b γ f v ≤ -((f v)^(1+3*ν₀/4)) := by
  obtain ⟨j,hj,hj'⟩ := choose_index hα hb.exponent.1
  have hj₀ : 0 < j := Nat.pos_of_ne_zero fun hj₀ => by norm_num [hj₀] at hj
  refine ⟨4*j,by positivity,fun K' => ?_⟩
  let B' := max B (2^(4*j)*K')
  obtain ⟨R,U,h⟩ := cuts K B'
  let r := (4*(2*((∫ z, Critical.kernel γ 3 z)+B))*b.betaTwo+2)/(bandCost l U ν₀*damping R)
  obtain ⟨M,hq⟩ := (eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (16*U)).and
      ((tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (max R r))))))
  refine ⟨M,zero_lt_one.trans_le (hq M le_rfl).1,?_⟩
  intro c C a A L f hf hk hB hP v hm ht hv
  obtain ⟨h₀,h₁,h₂⟩ := hq (f v) ht
  have hu := hf.density.pos v
  have hx := bracket_ge_one v
  have hv' := h₂.trans hv
  have hi : 2*(U/(f v * bracket v^j)) ≤ 1/8 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₁,le_mul_of_one_le_right hu.le (one_le_pow₀ hx (n := j))]
  have hh := fast_collision h hγ hb hf hm hk (hB.trans (le_max_left _ _)) hP (le_max_right _ _)
    (fast_scale h₀ hv hj) ((le_max_left _ _).trans hv') hi
  have hl := cubic_loss hγ hb.exponent.1 he hf.density hf.continuous hm hB v
  exact fast_balance h₀ hx hb.exponent.1 hj' (bandCost_pos hb.lower_pos h.angular _)
    (damping_pos h.radius) b.second_pos ((le_max_right _ _).trans hv') hl hh

end Late
end Continuation
end FengWangKac.Boltzmann

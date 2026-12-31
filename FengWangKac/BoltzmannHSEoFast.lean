import FengWangKac.BoltzmannHSEoFar

/-! # A high-speed maximum estimate uniform in both singular kernels -/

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

theorem fast (hb : PowerAngles b β ν₀ (π/2) l D) (hY : 0 < Y)
    (hγ₀ : VerySoft γ₀) (hα : 0 < α) (hq : q < 1) (K B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∀ K' : ℝ, ∃ M ≥ (1:ℝ),
      ∀ ⦃b' : Angular⦄ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
        Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
        LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
        Expected volume (fun w => f w^3) B →
        Expected volume (Relaxation.weight n f) K' →
        ∀ v, (∀ w, f w ≤ f v) → M ≤ f v → (f v)^α ≤ bracket v →
          softQ b' γ f v ≤ -((f v)^(1+q)) := by
  obtain ⟨j,hj₀,hj,hj'⟩ := fast_index hα hb.exponent.1
  refine ⟨4*j,by positivity,fun K' => ?_⟩
  let B' := max B (2^(4*j)*K')
  obtain ⟨R,U,h⟩ := cuts K B'
  let G := 1+Morrey.price γ₀
  let d := bandCost l 1 ν₀ * U^(-ν₀)
  have hd := mul_pos (bandCost_pos hb.lower_pos zero_lt_one ν₀)
    (Real.rpow_pos_of_pos h.angular (-ν₀))
  obtain ⟨M,hf₀⟩ := (eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (16*U)).and ((eventually_ge_atTop ((4*G*Y+2)/(d*damping R))).and
      ((tendsto_rpow_atTop hα).eventually (eventually_ge_atTop R))))))
  refine ⟨M,(hf₀ M le_rfl).1,?_⟩
  intro b' γ c C a A L f ho hγ he hf hk hB hP v hm ht hv
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hf₀ (f v) ht
  have hp := hf.density.pos v
  have hu := h.angular
  have ha := damping_pos h.radius
  have hx := bracket_ge_one v
  have hX := bracket_pos v
  have hi : 2*(U/(f v * bracket v^j)) ≤ 1/8 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h₁,le_mul_of_one_le_right hp.le (one_le_pow₀ hx (n := j))]
  have hh := collision ho hb hγ hf (show 0 < U/(f v*bracket v^j) by positivity)
    (hi.trans (by linarith [Real.two_le_pi]))
    (show 0 ≤ damping R*f v/bracket v^3 by positivity)
    (fun _ hs => Late.fast_drift h hγ hs hf.density hf.continuous hm hk
      (hB.trans (le_max_left _ _)) hP (le_max_right _ _) (Late.fast_scale h₀ hv hj)
      (h₃.trans hv) hi)
  have hz : bandCost l 1 ν₀ * (U/(f v * bracket v^j))^(-ν₀) =
      d * (f v * bracket v^j)^ν₀ := by
    rw [Real.div_rpow hu.le (by positivity),Real.rpow_neg
      (by positivity : 0 ≤ f v * bracket v^j),div_inv_eq_mul]
    unfold d
    ring
  rw [hz] at hh
  have hl : loss γ f v ≤ f v * G := by
    have hx' : Morrey.price γ ≤ Morrey.price γ₀ := Viscosity.radial_mono hγ₀ hγ he
    unfold G
    linarith only [unweighted hγ hf.density hf.continuous hm,h₀,
      mul_le_mul_of_nonneg_left hx' hp.le]
  exact fast_balance hα hb.exponent.1 hq h₀ hx hv hj' hY hd ha h₂ hl hh


end FengWangKac.Boltzmann.Continuation.Partial

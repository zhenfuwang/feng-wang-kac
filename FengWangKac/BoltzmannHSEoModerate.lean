import FengWangKac.BoltzmannHSEoNegative

/-! # Uniform dissipation and damping at moderate supercritical peaks -/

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

variable {j : ℝ}

private theorem algebra {F H G D E S W I : ℝ} (hM : 0 < M) (hD : 0 < D)
    (hY : 0 < Y)
    (hf : 2*F ≤ 4*(M*L)*Y + D*M*G - D*M*S)
    (hl : L ≤ H*I + E*J*M^p)
    (hg : G ≤ W*J*M^p)
    (hs : 4*Y*H*I + 2*M^q ≤ D*S) :
    F ≤ ((4*Y*E+D*W)/2)*J*M^(1+p) - M^(1+q) := by
  rw [Real.rpow_add hM, Real.rpow_add hM,Real.rpow_one]
  linarith only [hf,mul_le_mul_of_nonneg_left hl (mul_pos hM hY).le,
    mul_le_mul_of_nonneg_left hg (mul_pos hD hM).le,mul_le_mul_of_nonneg_left hs hM.le]

theorem moderate (H : Scales γ₀ ν₀ σ k p q j α) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hY : 0 < Y) (K B : ℝ) :
    ∃ G > (0:ℝ), ∃ M ≥ (1:ℝ), ∀ ⦃b' : Angular⦄ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      Dominates b b' Y → VerySoft γ → γ₀ ≤ γ →
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → Fisher.information f ≤ K →
      ∀ v, (∀ w, f w ≤ f v) → M ≤ f v → bracket v ≤ (f v)^α →
        softQ b' γ f v ≤ G*(1+Fisher.Center.diss b' γ f)*(f v)^(1+p) - (f v)^(1+q) := by
  obtain ⟨R,U,h⟩ := cuts K B
  obtain ⟨P,hP,hj⟩ := Nested.sharp hb H.law.angle.2 K B
  have hd := drain_pos h.radius hb.lower_pos ν₀
  have he := lossCost_pos H.law.positive hP ν₀
  have hw := toll_pos h.radius hP
  obtain ⟨M,hM⟩ := eventually_atTop.1 (threshold H hd (4*Y*Morrey.price γ₀))
  refine ⟨(4*Y*lossCost ν₀ σ P+drain R l ν₀*toll R P)/2,by positivity,max 1 M,
    le_max_left _ _,?_⟩
  intro b' γ c C a A L f ho hγ hh hf hk hB hi v hm ht hx
  obtain ⟨hv,hv'⟩ := max_le_iff.mp ht
  obtain ⟨ht₁,ht₂⟩ := hM (f v) hv'
  have hp := hf.density.pos v
  have hX := bracket_pos v
  have hJ : 1 ≤ 1+Fisher.Center.diss b' γ f :=
    le_add_of_nonneg_right (Fisher.Center.diss_nonneg b' γ hf.density)
  have hg : ∀ r, 0 < r → Morrey.mass v r f ≤
      P*bracket v^22*(1+Fisher.Center.diss b' γ f)*r^(2+ν₀) := by
    intro r hr
    rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall]
    refine (hj hγ hf hk hB hi _ (bracket_ge_one v) v (norm_le_bracket v) r hr).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (ho.diss hb.folded hγ hf)) (by positivity)) (by positivity)
  exact algebra hp hd hY
    (trade H.law h hb ho hγ hf hm hk hB hP (zero_le_one.trans hJ) hg ht₁)
    (moderate_cost H hγ hh hf.density hf.continuous hm hv hx hP hJ hg)
    (moderate_toll H hv hX hx hP h.radius hJ) (ht₂ _ hX hx)


end FengWangKac.Boltzmann.Continuation.Partial

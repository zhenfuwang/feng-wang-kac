import FengWangKac.BoltzmannHSEmExponents
import FengWangKac.BoltzmannHSEzGrowth

/-! # A negative drift at tall maxima with limited center dissipation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

namespace Moderate
open Fisher.LocalCap

variable {i : Fin 3} {v₀ : Velocity} {P Q I J H Y m : ℝ}

theorem loss_reduced (hγ : VerySoft γ) (hν : 0 < ν₀) (he : γ + ν₀ = -2)
    (hf : PositiveDensity f) (hc : Continuous f)
    (hB : Expected volume (fun w => f w^3) B) (hm : ∀ w, f w ≤ M)
    (hp : (∫ w in closedBall v (M^(slack ν₀)/M), f w^3) ≤ P/(M^(slack ν₀))^2) :
    Continuation.loss γ f v ≤ M^ν₀ * relative γ ν₀ (∫ z, kernel γ 3 z) P B M := by
  have h : Balance γ ν₀ 3 := ⟨hγ,hν,by norm_num,by linarith only [he]⟩
  have hM := (hf.pos v).trans_le (hm v)
  have hd : 0 < M^(-slack ν₀/4) := by positivity
  have hA : 0 < M^(slack ν₀) := by positivity
  have hl := loss_split h (div_pos hd hM) (div_pos hA hM) hf hc hm hB v
  rw [scale_inner he hd hM,scale_outer he hA hM,← mul_add] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))) le_rfl) (by positivity))

theorem peak_bound {q : ℝ} (hM : 0 < M) (hx : 0 < x) (ha : x ≤ M^α)
    (hB : 0 < B) (hP : 0 < P) (hK : 0 < K)
    (hl : L ≤ M^ν₀ * H) (hs : 4*B * ((M^α)^3 * H) + 2*M^(3*α - ν₀/4) ≤ P*K)
    (hq : 2*q ≤ 4*(M*L)*B - (P*M^ν₀)*(K*M/x^3)) :
    q ≤ -(M^(1+3*ν₀/4)) := by
  have hr : 0 < M^α := by positivity
  have hh : M^(3*α - ν₀/4) * (M*M^ν₀/(M^α)^3) = M^(1+3*ν₀/4) := by
    rw [← Real.rpow_mul_natCast hM.le,show M*M^ν₀ = M^(1+ν₀) by rw [Real.rpow_add hM,Real.rpow_one],
      ← Real.rpow_sub hM,← Real.rpow_add hM]
    congr 1
    push_cast
    ring
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ M*M^ν₀/(M^α)^3 by positivity)
  rw [add_mul,mul_assoc 2,hh] at h₁
  have h₂ : 4 * B * ((M^α)^3 * H) * (M*M^ν₀/(M^α)^3) = 4*(M*(M^ν₀ * H))*B := by
    field_simp
  have h₃ : P*K * (M*M^ν₀/(M^α)^3) ≤ (P*M^ν₀)*(K*M/x^3) := by
    calc
      _ = (P*M^ν₀)*(K*M/(M^α)^3) := by ring
      _ ≤ _ := by gcongr
  linarith only [h₁,h₂,h₃,hq,mul_le_mul_of_nonneg_left hl (show 0 ≤ M*B by positivity)]

theorem damping (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (he : γ + ν₀ = -2) (K B : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → Fisher.information f ≤ K →
      Fisher.Center.diss b γ f ≤ M^(ν₀/4) →
      ∀ v, (∀ w, f w ≤ f v) → f v = M → bracket v ≤ M^(power γ ν₀) →
        softQ b γ f v ≤ -(M^(1+3*ν₀/4)) := by
  obtain ⟨S,U,h⟩ := cuts K B
  have hc := bandCost_pos hb.lower_pos h.angular ν₀
  have hd := damping_pos h.radius
  obtain ⟨P,hs⟩ := small_cubic hγ hb he K B
  have hu : ν₀ ≤ 1 := by linarith [hγ.1]
  have ht := weighted_limit hγ hb.exponent.1 hu (∫ z, kernel γ 3 z) P B (4*b.betaTwo)
  filter_upwards [hs,ht.eventually (ge_mem_nhds (mul_pos hc hd)),
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*U/π)] with M h₁ h₂ hM h₃
  intro c C a A L f hf hk hB hi hD v hm hmv hv
  subst M
  have hp := hf.density.pos v
  have ha : 2*(U/f v) ≤ π/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [(div_le_iff₀ pi_pos).mp h₃]
  have hv' := (norm_le_bracket v).trans (hv.trans
    (Real.rpow_le_rpow_of_exponent_le hM (power_bounds hγ hb.exponent.1 hu).1))
  have hl := loss_reduced hγ hb.exponent.1 he hf.density hf.continuous hB hm
    (h₁ hf hk hB hi hD hm v hv')
  exact peak_bound hp (bracket_pos v) hv b.second_pos hc hd hl h₂
    (h.collision hγ hb hf hm hk hB ha)

end Moderate


end FengWangKac.Boltzmann.Continuation.Critical

import FengWangKac.BoltzmannHSEySmall

/-! # A critical high peak with positive production carries local Fisher mass -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Critical
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}

theorem loss_absorption {q h X Y : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hM : 0 < M) (hY : 0 < Y) (hB : 0 < B) (hX : 0 < X) (hx : X ≤ R)
    (hl : h ≤ Y * (c*d/(4*B*R^3)))
    (hq : 2*q ≤ 4*(M*h)*B - (c*Y)*(d*M/X^3)) : q ≤ 0 := by
  have hR := hX.trans_le hx
  have hi : 4*(M*h)*B ≤ (c*Y)*(d*M/X^3) := by
    calc
      _ ≤ 4*(M*(Y*(c*d/(4*B*R^3))))*B := by gcongr
      _ = (c*Y)*(d*M/R^3) := by field_simp
      _ ≤ (c*Y)*(d*M/X^3) := by gcongr
  linarith only [hi,hq]

/-- A peak above the threshold with positive collision term must carry
a fixed amount of cubic mass in a ball at reciprocal height scale. -/
theorem peak_cube (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ + ν₀ = -2) (hR : 0 < R) (K B : ℝ) :
    ∃ M > (0:ℝ), ∃ ε > (0:ℝ), ∃ U > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → ∀ v, bracket v ≤ R → M ≤ f v →
      (∀ w, f w ≤ f v) → 0 < softQ b γ f v →
      ε ≤ (∫ w in closedBall v (U/f v), f w^3) := by
  obtain ⟨S,A,h⟩ := cuts K B
  have hA := h.angular
  have hc := bandCost_pos hb.lower_pos hA ν₀
  have hd := damping_pos h.radius
  have hp := b.second_pos
  have hη : 0 < bandCost l A ν₀ * damping S / (4*b.betaTwo*R^3) := by positivity
  obtain ⟨ε,hε,U,hU,hl⟩ := loss_if_small hγ hb.exponent.1 he hη B
  refine ⟨4*A/π,by positivity,ε,hε,U,hU,?_⟩
  intro c C a A' L f hf hk hB v hv hM hm hq
  have hv' := hf.density.pos v
  have ha : 2*(A/f v) ≤ π/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hv']
    linarith only [(div_le_iff₀ pi_pos).mp hM]
  have hi := h.collision hγ hb hf hm hk hB ha
  by_contra! hn
  exact hq.not_ge (loss_absorption hc hd hv' (by positivity) hp (bracket_pos _) hv
    (hl hf.density hf.continuous hB _ _ hm hn.le) hi)

/-- The lower bound on the integral of the squared logarithmic gradient
is independent of the high peak and the logarithmic slice constants. -/
theorem peak_gradient (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : γ + ν₀ = -2) (hR : 0 < R) (K B : ℝ) :
    ∃ M > (0:ℝ), ∃ δ > (0:ℝ), ∃ U > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (Relaxation.weight 2 f) K →
      Expected volume (fun w => f w^3) B → ∀ v, bracket v ≤ R → M ≤ f v →
      (∀ w, f w ≤ f v) → 0 < softQ b γ f v →
      δ ≤ (∫ w in closedBall v (U/f v), f w * ‖logGradient f w‖^2) := by
  obtain ⟨M,hM,ε,hε,U,hU,h⟩ := peak_cube hb hγ he hR K B
  obtain ⟨δ,hδ,U',hU',hc⟩ := concentration hε hU B
  refine ⟨M,hM,δ,hδ,U',hU',?_⟩
  intro c C a A L f hf hk hB v hv ht hm hq
  exact hc hf hB v _ (hM.trans_le ht) (h hf hk hB v hv ht hm hq)

end FengWangKac.Boltzmann.Continuation.Critical

import FengWangKac.BoltzmannMorreyClip

/-! # The mass threshold for dissipation on a single angular band -/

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
namespace Morrey

theorem comparison (hγ : VerySoft γ) (hs : FoldAngle s) (hR : 0 < R) (ha : s ≤ 2*r)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B) :
    1 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s +
      (1/R^2) * (K+B) + (2*R/f v) * ((tan (s/2)^3)⁻¹ * mass v (span R * bracket v * r) f) := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hd : Decay.Background f (f v) :=
    ⟨hc,fun w => (hf.pos w).le,hm,hf.integrable,hf.mass.le⟩
  have hi : Expected (spinLaw γ) (fun x => (f v - f (v + recoil s x)) * f (partner v x))
      (deficit γ f v s) := ⟨deficit_int hγ hd v s,le_rfl⟩
  have hh := hi.scale (by positivity : 0 ≤ 2*((1+R)^3 * bracket v^3)/f v)
  have hk' := partner_expected γ v (by unfold Relaxation.weight bracket; fun_prop) hk
  have hb' := partner_expected γ v (by fun_prop) hb
  have hx := (hk'.add hb').scale (by positivity : 0 ≤ 1/R^2)
  have hz := (recoil_expected γ v hs (local_measurable hc v (span R * bracket v * r))
    (local_expected hf _ _)).scale (by positivity : 0 ≤ 2*R/f v)
  obtain ⟨hi',he⟩ := partner_volume γ v hc.measurable hf.integrable
  rw [hf.mass] at he
  have ht := (hh.add hx).add hz
  refine he.symm.trans_le ((integral_mono hi' ht.integrable ?_).trans ht.le)
  intro x
  exact clip hp hR (hf.pos _).le ⟨(hf.pos _).le,hm _⟩ (Spread.weight_nonneg γ x)
    (by positivity) (clip_weight hγ hR v x)
    (local_nonneg hf _ _ _) (fun h => indicator_of_mem (recoil_local hs ha hR v x h) _)

theorem errors (h : Cuts K B R A) (hM : 0 < M) (hs : FoldAngle s) (ha : r ≤ s)
    (hr : 0 < r) (hm : 64*R*m ≤ M*r^3) :
    (1/R^2) * (K+B) + (2*R/M) * ((tan (s/2)^3)⁻¹ * m) ≤ 1/2 := by
  have hR := h.radius
  have ht : 0 < tan (s/2) := by linarith [tan_lower hs,hs.1]
  have he : r ≤ 2*tan (s/2) := by linarith only [tan_lower hs,ha]
  rw [show (1:ℝ)/2 = 1/4+1/4 by norm_num]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h.tail]
  · field_simp
    linarith only [hm,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le he 3) hM.le]

theorem lower (h : Cuts K B R U) (hγ : VerySoft γ) (hs : FoldAngle s)
    (hf : PositiveDensity f) (hc : Continuous f) (hm : ∀ w, f w ≤ f v)
    (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun v => f v^3) B)
    (hr : 0 < r) (ha : s ∈ band r)
    (he : 64*R*mass v (span R * bracket v * r) f ≤ f v*r^3) :
    damping R * f v / bracket v^3 ≤ deficit γ f v s := by
  have hp := hf.pos v
  have hv := bracket_pos v
  have hR := h.radius
  have hi : 1/2 ≤ (2*((1+R)^3 * bracket v^3)/f v) * deficit γ f v s := by
    linarith only [comparison hγ hs hR ha.2 hf hc hm hk hb,errors h hp hs ha.1.le hr he]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hi
  unfold damping
  field_simp
  linarith only [hi]

end Morrey
end Continuation
end FengWangKac.Boltzmann

import FengWangKac.BoltzmannHSLlMix

/-! # An explicit class of perturbations: every interpolation direction from a Maxwellian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Damping
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


def entropyCap (C a T : ℝ) :=
  log C - log (thermalScale T) + (1/(2*T)) * moment 2 (bell C a)

theorem entropy_cap (hf : Datum f C a L) (hT : 0 < T) :
    velocityEntropy f (thermal T 0) ≤ entropyCap C a T := by
  have hg := thermal_datum hT
  have hi := entropy_int hf.density hf.slice.bounds hg.density hg.slice.bounds
  have hd : 0 < 1/(2*T) := by positivity
  have hh := (hf.density.integrable.const_mul (log C - log (thermalScale T))).add
    ((weight_int hf.slice (by decide : 0 < 2)).const_mul (1/(2*T)))
  refine (integral_mono hi hh ?_).trans ?_
  swap
  · simp only [Pi.add_apply]
    rw [integral_add (hf.density.integrable.const_mul _)
      ((weight_int hf.slice (by decide : 0 < 2)).const_mul _),
      integral_const_mul,integral_const_mul,hf.density.mass,mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (datum_moment hf (by decide : 0 < 1)) hd.le)
  intro v
  simp only [Pi.add_apply]
  rw [log_div (hf.density.pos v).ne' (hg.density.pos v).ne',thermal,bell,sub_zero,
    log_mul (thermalScale_pos hT).ne' (exp_pos _).ne',log_exp,Relaxation.weight,bracket_sq]
  have hlo := Real.log_le_log (hf.density.pos v)
    ((hf.upper v).trans (bell_cap hf.amplitude.le hf.decay.le v))
  linarith only [mul_le_mul_of_nonneg_left hlo (hf.density.pos v).le,mul_pos hd (hf.density.pos v)]

/-- Every admissible perturbation direction works, with a common
segment length as long as the three initial bounds are uniform. -/
theorem mixture_segment (hb : PowerAngles b β ν₀ (π/2) l D)
    (h₀ : VerySoft γ₀) (hT : 0 < T) (C a L : ℝ) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ M > (0 : ℝ),
      ∀ ⦃γ Λ δ : ℝ⦄ ⦃f : Velocity → ℝ⦄
        (_hf : Datum f C a L) (hγ : VerySoft γ), γ₀ ≤ γ →
      Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ → δ ∈ Icc 0 r →
      ∃ L', ∃ hm : Datum (mix δ (thermal T 0) f) (max (thermalScale T) C) (min (1/(2*T)) a) L',
      ∃ u, GlobalClassical b γ u ∧
        Conclusions b γ (mix δ (thermal T 0) f) (max (thermalScale T) C)
          (min (1/(2*T)) a) L' u (particles hm.slice hb.folded hγ) ∧
        ∀ t ≥ 0, ∀ y, u t y ≤ M := by
  let d := 2*(1/(2*T))
  obtain ⟨M,hM,η,hη,h⟩ := gaussian_neighbourhood hb h₀ hT (max (thermalScale T) C)
    (min (1/(2*T)) a) (max (max d L) (max (d+d^2) (L+L^2) + (max d L)^2))
  let E := |entropyCap C a T| + 1
  have hE : 0 < E := by unfold E; positivity
  refine ⟨min (η/E) 1,⟨lt_min (div_pos hη hE) one_pos,min_le_right _ _⟩,M,hM,?_⟩
  intro γ Λ δ f hf hγ he hg hd hδ
  have hδ' : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.1,hδ.2.trans (min_le_right _ _)⟩
  have hm := (thermal_datum hT).mix hf hδ'
  refine ⟨_,hm,h hm hγ he hg hd ((entropy_mix hf (thermal_datum hT) hδ').trans ?_)⟩
  have hcap : velocityEntropy f (thermal T 0) ≤ E := (entropy_cap hf hT).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul_of_nonneg_left hcap hδ.1).trans
    ((le_div_iff₀ hE).mp (hδ.2.trans (min_le_left _ _)))

end Continuation.Damping
end FengWangKac.Boltzmann

import FengWangKac.BoltzmannAppendixMajorant

/-! # Differentiability in time throughout the disk of convergence -/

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

theorem differentiated_geometric (hd : 0 ≤ d) (hd' : d < 1) (C : ℝ) :
    Summable fun i : ℕ => C * (((i:ℝ)+1) * d^i) := by
  have hi : Summable fun i : ℕ => (i:ℝ) * d^i := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖d‖ < 1 by rwa [Real.norm_of_nonneg hd])
  simpa only [add_mul,one_mul] using
    (hi.add (summable_geometric_of_lt_one hd hd')).mul_left C

namespace Major

theorem derived_term (h : Major n seq K A L R) (ht : |t| * A ≤ d) (i : ℕ) :
    Guard n (fun v => t^i * derived seq i v) (K*A*(((i:ℝ)+1)*d^i)) L R := by
  have hk := h.amplitude
  have ha := h.growth
  refine (((h.bound (i+1)).scale ((i:ℝ)+1)).scale (t^i)).mono (zero_le_one.trans h.scale) ?_
  rw [abs_pow,abs_of_pos (by positivity : (0:ℝ) < (i:ℝ)+1),pow_succ]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht i)
      (by positivity : (0:ℝ) ≤ (i:ℝ)+1)) (mul_pos hk ha).le)
  rw [mul_pow]
  ring

theorem derived_guard (h : Major n seq K A L R) (ht : |t| * A < 1) :
    Guard n (series (derived seq) t)
      (∑' i : ℕ, K*A*(((i:ℝ)+1)*(|t| * A)^i)) L R :=
  guard_tsum (differentiated_geometric (mul_nonneg (abs_nonneg _) h.growth.le) ht _)
    (h.derived_term (t := t) le_rfl)

theorem time (h : Major n seq K A L R) (ht : |t| * A < 1) (v : Velocity) :
    HasDerivAt (fun r => series seq r v) (series (derived seq) t v) t := by
  have ha := h.growth
  obtain ⟨r,htr,hr⟩ := exists_between ((lt_div_iff₀ ha).mpr ht)
  have hr₀ := (abs_nonneg _).trans_lt htr
  have hr' := (lt_div_iff₀ ha).mp hr
  have hmem : t ∈ Ioo (-r) r := abs_lt.mp htr
  have hsub (y : ℝ) (hy : y ∈ Ioo (-r) r) : |y| * A ≤ r*A :=
    mul_le_mul_of_nonneg_right (abs_lt.mpr hy).le ha.le
  have hs := differentiated_geometric (mul_pos hr₀ ha).le hr' (K*A)
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun i y => y^(i+1) * seq (i+1) v) (g' := fun i y => y^i * derived seq i v)
    hs isOpen_Ioo isPreconnected_Ioo (by
      intro i y _
      convert (hasDerivAt_pow (i+1) y).mul_const (seq (i+1) v) using 1
      simp only [derived,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring) (fun i y hy => (Real.norm_eq_abs _).trans_le
        ((h.derived_term (hsub y hy) i).cap.sup.bound v))
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_neg_of_pos hr₀,hr₀⟩) (by simp; exact summable_zero) hmem
  refine (hd.const_add (seq 0 v)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with y hy
  have hy' := h.summable ((hsub y hy).trans_lt hr') v
  rw [series,hy'.tsum_eq_zero_add,pow_zero,one_mul]

end Major

end Regularized
end Appendix

end FengWangKac.Boltzmann

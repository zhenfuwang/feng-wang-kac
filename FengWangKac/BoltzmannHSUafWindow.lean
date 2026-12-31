import FengWangKac.BoltzmannHSUafUniform

/-! # Strong spacetime convergence of the densities and their time derivatives -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



open StrongLimit
variable {b' : Angular} {se : ℕ → Velocity → ℝ} {W₁ W₂ : Rate}

def discrepancy (S : Scheme b γ f) (u : ℝ → Velocity → ℝ) (n : ℕ) (z : ℝ × Velocity) :=
  |S.path n z.1 z.2 - u z.1 z.2| +
  |softQ (S.law n) (exponent γ n) (S.path n z.1) z.2 - flux b γ (u z.1) z.2|

def distance (S : Scheme b γ f) (u : ℝ → Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ v, discrepancy S u n (t,v)

theorem discrepancy_meas (H : S.Limit φ u) (hT : 0 ≤ T) (n : ℕ) :
    AEStronglyMeasurable (discrepancy S u n) (window T) := by
  obtain ⟨_,_,_,_,_,h⟩ := S.regular n T hT
  have hm := h.curve.measurable
  have h₁ := (hm.sub H.joint).abs
  have h₂ := ((measurable_softQ (S.law n) (exponent γ n) hm).sub
    (flux_joint b γ H.joint)).abs
  refine (h₁.add h₂).aestronglyMeasurable.congr ?_
  filter_upwards [window_time T] with z hz
  simp only [Function.uncurry,discrepancy,freeze_eq _ (Ioo_subset_Icc_self hz)]

theorem discrepancy_nonneg (S : Scheme b γ f) (u : ℝ → Velocity → ℝ) (n : ℕ)
    (z : ℝ × Velocity) : 0 ≤ discrepancy S u n z := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem discrepancy_terms (H : S.Limit φ u) (ht : 0 ≤ t) (n : ℕ) :
    Integrable (fun v => |S.path n t v-u t v|) ∧
    Integrable (fun v => |softQ (S.law n) (exponent γ n) (S.path n t) v-flux b γ (u t) v|) := by
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n ht
  exact ⟨(hf.density.integrable.sub (H.density t ht).integrable).abs,
    ((soft_int hf (S.first_law n).folded (S.kinetic n)).sub
      (flux_integrable (H.difference_integrable ht))).abs⟩

theorem distance_eq (H : S.Limit φ u) (ht : 0 ≤ t) (n : ℕ) :
    distance S u n t = velocityL1 (S.path n t) (u t) +
      velocityL1 (softQ (S.law n) (exponent γ n) (S.path n t)) (flux b γ (u t)) := by
  obtain ⟨h₁,h₂⟩ := discrepancy_terms H ht n
  exact integral_add h₁ h₂

theorem distance_bound (H : S.Limit φ u) (ht : 0 ≤ t) (n : ℕ) :
    ‖distance S u n t‖ ≤ 2 + errorPrice S := by
  rw [distance_eq H ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ (velocity_bound H ht n))
  have h₁ := S.positive n ht
  have h₂ := H.density t ht
  have he := integral_mono (discrepancy_terms H ht n).1 (h₁.integrable.add h₂.integrable)
    (fun v => show |S.path n t v-u t v| ≤ _ from
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (h₁.pos v).le,abs_of_nonneg (h₂.nonneg v)]; rfl))
  rw [integral_add' h₁.integrable h₂.integrable,h₁.mass,h₂.mass,one_add_one_eq_two] at he
  rw [Real.norm_of_nonneg (show 0 ≤ velocityL1 _ _ from
    integral_nonneg fun _ => abs_nonneg _)]
  exact he

theorem discrepancy_int (H : S.Limit φ u) (hT : 0 ≤ T) (n : ℕ) :
    Integrable (discrepancy S u n) (window T) := by
  have hm := discrepancy_meas H hT n
  refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨h₁,h₂⟩ := discrepancy_terms H ht.1.le n
    exact h₁.add h₂
  refine (integrableOn_const (C := 2+errorPrice S) measure_Ioo_lt_top.ne).mono'
    hm.norm.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [Real.norm_of_nonneg (discrepancy_nonneg S _ _ _)]
  exact distance_bound H ht.1.le n

theorem discrepancy_converges (H : S.Limit φ u) (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ z, discrepancy S u (φ n) z ∂window T) atTop (𝓝 0) := by
  have hI (n) := discrepancy_int H hT (φ n)
  unfold window at *
  simp_rw [fun n => integral_prod _ (hI n)]
  conv_rhs => rw [← integral_zero (α := ℝ) (μ := volume.restrict (Ioo 0 T)) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2+errorPrice S)
    (fun n => (hI n).integral_prod_left.aestronglyMeasurable)
    (integrableOn_const measure_Ioo_lt_top.ne) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact distance_bound H ht.1.le (φ n)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hh := (H.strong t ht.1.le).add (velocity_converges H ht.1.le)
  rw [zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun n => (distance_eq H ht.1.le (φ n)).symm)

theorem subsequence (H : S.Limit φ u) (hT : 0 ≤ T) :
    ∃ η : ℕ → ℕ, StrictMono η ∧
      ∀ᵐ z ∂window T, Tendsto (fun n => discrepancy S u (φ (η n)) z) atTop (𝓝 0) := by
  have hi (n) := discrepancy_int H hT (φ n)
  let V (n : ℕ) := (hi n).toL1 (discrepancy S u (φ n))
  have hv (n) : ⇑(V n) =ᵐ[window T] discrepancy S u (φ n) := (hi n).coeFn_toL1
  have hh : Tendsto V atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ((discrepancy_converges H hT).congr' ?_)
    filter_upwards with n
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [hv n] with z hz
    rw [hz,Real.norm_of_nonneg (discrepancy_nonneg S _ _ z)]
  obtain ⟨η,hη,h⟩ := (tendstoInMeasure_of_tendsto_Lp hh).exists_seq_tendsto_ae
  refine ⟨η,hη,?_⟩
  filter_upwards [h,ae_all_iff.mpr hv,Lp.coeFn_zero ℝ 1 (window T)] with z hz he h₀
  rw [h₀] at hz
  exact hz.congr' (Eventually.of_forall fun n => he (η n))

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore

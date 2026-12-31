import FengWangKac.BoltzmannHSUafOrbit

/-! # Strong convergence of signed collision measures over the approximating rates -/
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

def comparison (S : Scheme b γ f) := augment b S.extra zero_le_one

def rate (S : Scheme b γ f) (n : ℕ) := full (S.law n) (exponent γ n)

theorem comparison_first (S : Scheme b γ f) : FirstMoment (comparison S) := by
  have h := augment_adds b S.extra zero_le_one
  refine ⟨h.folded S.base.folded S.first.folded,?_⟩
  rw [comparison,h.angle zero_le_one,ENNReal.ofReal_one,one_smul,integrable_add_measure]
  exact ⟨S.base.first,S.first.first⟩

theorem comparison_le (S : Scheme b γ f) (n : ℕ) (x : Event) :
    rate S n x ≤ full (comparison S) γ x + full (comparison S) (-2) x := by
  rcases x with ⟨p,σ⟩
  by_cases hs : speed p = 0
  · simp [rate,full,isotropic,hs]
  have hp := (speed_nonneg p).lt_of_ne (Ne.symm hs)
  rw [rate,full_eq hs,full_eq hs,full_eq hs,← add_mul]
  refine mul_le_mul ?_ ?_ ((S.law n).nonneg _) (by positivity)
  · rcases le_total (speed p) 1 with hr|hr
    · exact (Real.rpow_le_rpow_of_exponent_ge hp hr (exponent_range S.below n).1.le).trans
        (le_add_of_nonneg_right (by positivity))
    exact (Real.rpow_le_rpow_of_exponent_le hr (exponent_range S.below n).2).trans
      (le_add_of_nonneg_left (by positivity))
  rw [S.adds n,comparison,augment_adds _ _ zero_le_one _]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (S.range n).2 (S.extra.nonneg _))

def signed (W : Rate) (f : Velocity → ℝ) (x : Event) := W x * difference f x

theorem signed_integrable (hi : Integrable (difference f) W.law) :
    Integrable (signed W f) events := W.pair.law_integrable.mp hi

theorem signed_meas (W : Rate) (hf : Measurable f) : Measurable (signed W f) :=
  W.measurable.mul (difference_meas hf)

def eventGap (W W' : Rate) (f g : Velocity → ℝ) :=
  ∫ x, |signed W f x - signed W' g x| ∂events

theorem eventGap_nonneg (W W' : Rate) (f g : Velocity → ℝ) : 0 ≤ eventGap W W' f g :=
  integral_nonneg fun _ => abs_nonneg _

theorem eventGap_same (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) :
    eventGap (full b γ) (full b γ) f g = StrongLimit.gap b γ f g := by
  unfold StrongLimit.gap eventGap signed
  rw [show (full b γ).law = (full b γ).pair.law from rfl,
    (full b γ).pair.law_integral]
  simp_rw [← mul_sub,abs_mul,abs_of_nonneg ((full b γ).nonneg _)]
  rfl

theorem gap_integrable (hf : Integrable (difference f) W.law)
    (hg : Integrable (difference g) W'.law) :
    Integrable (fun x => |signed W f x - signed W' g x|) events :=
  ((signed_integrable hf).sub (signed_integrable hg)).abs

theorem fixed_limit (H : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun n => eventGap (rate S (φ n)) (full b γ) (u t) (u t)) atTop (𝓝 0) := by
  have hf := (H.density t ht).measurable
  have he := comparison_first S
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have hA := (signed_integrable ((limit_control H ht S.soft).integrable he)).abs
  have hB := (signed_integrable ((limit_control H ht h₂).integrable he)).abs
  have hC := (signed_integrable (H.difference_integrable ht)).abs
  conv_rhs => rw [← integral_zero (α := Event) (μ := events) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((signed_meas (rate S (φ n)) hf).sub (signed_meas _ hf)).abs.aestronglyMeasurable)
    ((hA.add hB).add hC) (fun n => ae_of_all _ fun x => ?_) ?_
  · simp only [Real.norm_eq_abs,abs_abs,Pi.add_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    simp only [signed,abs_mul,abs_of_nonneg ((rate S _).nonneg _),
      abs_of_nonneg ((full _ _).nonneg _)]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (comparison_le S _ _) (abs_nonneg _)
  filter_upwards with x
  have hh := (((S.full_limit x).comp H.strict.tendsto_atTop).mul_const (difference (u t) x))
  simpa only [Function.comp_apply,sub_self,abs_zero] using (hh.sub_const
    (full b γ x * difference (u t) x)).abs

theorem event_converges (H : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun n => eventGap (rate S (φ n)) (full b γ) (S.path (φ n) t) (u t))
      atTop (𝓝 0) := by
  have hb := comparison_first S
  have hh (κ : ℝ) (hκ : VerySoft κ) :
      Tendsto (fun n => eventGap (full (comparison S) κ) (full (comparison S) κ)
        (S.path (φ n) t) (u t)) atTop (𝓝 0) := by
    simp_rw [eventGap_same]
    exact gap_converges (limit_control H ht hκ)
      (fun _ => path_control S ht hκ _) hκ hb (H.strong t ht)
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have hr := ((hh γ S.soft).add (hh _ h₂)).add (fixed_limit H ht)
  rw [zero_add,zero_add] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ => eventGap_nonneg _ _ _ _) (Eventually.of_forall fun n => ?_)
  have hg (κ : ℝ) (hκ : VerySoft κ) := gap_integrable
    ((path_control S ht hκ (φ n)).integrable hb) ((limit_control H ht hκ).integrable hb)
  have hA := hg γ S.soft
  have hB := hg _ h₂
  have hC := gap_integrable
    ((limit_control H ht (S.kinetic (φ n))).integrable (S.first_law (φ n)))
    (H.difference_integrable ht)
  have hD := gap_integrable
    ((path_control S ht (S.kinetic (φ n)) (φ n)).integrable (S.first_law (φ n)))
    (H.difference_integrable ht)
  unfold eventGap rate
  rw [← integral_add' hA hB,← integral_add' (hA.add hB) hC]
  refine integral_mono hD ((hA.add hB).add hC) (fun x => ?_)
  simp only [Pi.add_apply]
  refine (abs_sub_le _ (signed (rate S (φ n)) (u t) x) _).trans (add_le_add ?_ le_rfl)
  simp only [signed,rate,← mul_sub,abs_mul,abs_of_nonneg ((full _ _).nonneg _)]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (comparison_le S _ _) (abs_nonneg _)

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore

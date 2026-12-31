import FengWangKac.BoltzmannHSUcCommon

/-! # Propagation of a common Cauchy modulus over a short time interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {b' : Angular} {S : Set (Velocity → ℝ)}

def UniformMixed (S : Set (Velocity → ℝ)) : Prop :=
  ∀ ε > 0, ∃ δ ∈ Ioc (0:ℝ) 1, ∀ f ∈ S, CauchyAt f ε δ

def reach (S : Set (Velocity → ℝ)) (b : Angular) (γ M C a τ : ℝ) :=
  {g : Velocity → ℝ | ∃ (b' : Angular) (u : ℝ → Velocity → ℝ) (T t : ℝ),
    Below b' b ∧ Strip b' γ u T M C a ∧ u 0 ∈ S ∧ t ∈ Icc (0:ℝ) T ∧ t ≤ τ ∧ u t = g}

theorem choose_cut (hK : 0 < K) (ha : 0 < a) (hε : 0 < ε) :
    ∃ R ≥ (1:ℝ), ∀ t ∈ Icc (0:ℝ) (a/(8*K)),
      exp (exponent K R*t) * (2*exp (-(a/2)*R^2)) ≤ ε := by
  obtain ⟨r,hr⟩ := Decay.gaussian_far 2 (show 0 < a/4 by positivity) hε
  let R := max r 1
  have hv : ‖R • pole.1‖ = R := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans (le_max_right _ _)),unit_norm,mul_one]
  have hi := hr (R • pole.1) ((le_max_left _ _).trans hv.symm.le)
  rw [bell,hv] at hi
  refine ⟨R,le_max_right _ _,fun t ht => ?_⟩
  rw [mul_left_comm,← Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two) hi
  have hx : exponent K R * (a/(8*K)) = a/4 * R^2 := by unfold exponent; field_simp; ring
  unfold exponent at *
  linarith only [hx,mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*K*R^2 by positivity)]

theorem UniformMixed.step (hS : UniformMixed S) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (ha : 0 < a) :
    UniformMixed (reach S b γ M C a (a/(8*cost b γ M C a))) := by
  intro ε hε
  obtain ⟨R,hR,hr⟩ := choose_cut (cost_pos hb hM hC ha γ) ha hε
  have hx := exp_pos (-(a/2)*R^2)
  obtain ⟨d,hd,hi⟩ := hS _ (mul_pos two_pos hx)
  have hw : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 d := Ioc_mem_nhdsGT hd.1
  obtain ⟨δ,hδ,hm⟩ := (hw.and (hb.vanish.eventually (gt_mem_nhds hx))).exists
  have he : δ ∈ Ioc (0:ℝ) 1 := ⟨hδ.1,hδ.2.trans hd.2⟩
  refine ⟨δ,he,?_⟩
  rintro _ ⟨b',u,T,t,hs,hu,hf,ht,ht',rfl⟩
  have hB : level a R (modulus b δ) ≤ 2*exp (-(a/2)*R^2) := by unfold level; linarith
  exact (hu.propagate hb hγ hs hR he ((hi _ hf).reduce le_rfl hδ.2) hB ht).reduce
    (hr t ⟨ht.1,ht'⟩) le_rfl

theorem UniformMixed.subset {S' : Set (Velocity → ℝ)} (hS : UniformMixed S)
    (h : S' ⊆ S) : UniformMixed S' := by
  intro ε hε
  obtain ⟨δ,hd,hi⟩ := hS ε hε
  exact ⟨δ,hd,fun f hf => hi f (h hf)⟩

theorem UniformMixed.iterate (hS : UniformMixed S) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (ha : 0 < a) (r : ℝ) :
    UniformMixed (reach S b γ M C a r) := by
  let τ := a/(8*cost b γ M C a)
  have hτ : 0 < τ := div_pos ha (mul_pos (by norm_num) (cost_pos hb hM hC ha γ))
  have hi (n : ℕ) : UniformMixed (reach S b γ M C a (n*τ)) := by
    induction n with
    | zero =>
      apply hS.subset
      rintro _ ⟨b',u,T,t,_,_,hu,ht,h,rfl⟩
      simp only [Nat.cast_zero,zero_mul] at h
      rwa [le_antisymm h ht.1]
    | succ n ih =>
      refine (ih.step hb hγ hM hC ha).subset ?_
      rintro _ ⟨b',u,T,t,hs,hu,hf,ht,h,rfl⟩
      let s := min t (n*τ)
      have h₀ : 0 ≤ s := le_min ht.1 (by positivity)
      have h₁ : s ≤ t := min_le_left _ _
      have h₂ : t-s ≤ τ := by
        rw [Nat.cast_succ,add_mul,one_mul] at h
        rw [sub_le_comm]
        exact le_min (sub_le_self _ hτ.le) (sub_le_iff_le_add.mpr h)
      have hv := hu.shift h₀ (sub_nonneg.mpr h₁) (by rw [add_sub_cancel]; exact ht.2 : s+(t-s) ≤ T)
      refine ⟨b',_,t-s,t-s,hs,hv,?_,right_mem_Icc.mpr (sub_nonneg.mpr h₁),h₂,?_⟩
      · simp only [add_zero]
        exact ⟨b',u,T,s,hs,hu,hf,⟨h₀,h₁.trans ht.2⟩,min_le_right _ _,rfl⟩
      rw [add_sub_cancel]
  obtain ⟨n,hn⟩ := exists_nat_gt (r/τ)
  refine (hi n).subset ?_
  rintro _ ⟨b',u,T,t,hs,hu,hf,ht,h,rfl⟩
  exact ⟨b',u,T,t,hs,hu,hf,ht,h.trans ((div_lt_iff₀ hτ).mp hn).le,rfl⟩

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann

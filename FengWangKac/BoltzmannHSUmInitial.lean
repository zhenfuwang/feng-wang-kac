import FengWangKac.BoltzmannHSUmRegular

/-! # Uniform initial bounds and exclusion of bursts near the initial time -/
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

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
theorem scheme_initial (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Viscosity.Scheme b γ f) :
    ∃ M > (0:ℝ), ∃ T > (0:ℝ), ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ v, S.path n t v ≤ M := by
  obtain ⟨_,Z,_,_,_,hf⟩ := S.slice 0 le_rfl
  rw [S.initial] at hf
  obtain ⟨M,hM,δ,hδ,hm⟩ := stay_bounded S.soft hb
    (add_pos b.second_pos S.extra.second_pos) f Z Z
  have hL := S.modulus_pos
  refine ⟨M,hM,δ/S.modulus,by positivity,fun n t ht v => ?_⟩
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n (δ/S.modulus) (by positivity)
  have hcap (w) : S.path n 0 w ≤ Z := by rw [S.initial]; exact hf.bounds.upper_const w
  refine hm (Dominates.of_scheme S n) (S.kinetic n) (Viscosity.exponent_range S.below n).1.le
    (S.gap n) (Viscosity.Scheme.square γ n) hu (S.initial n)
    (left_mem_Icc.mpr hu.time) hcap ?_ t ht v
  intro s hs
  refine ⟨f,hf.density.integrable,fun y => (hf.density.pos y).le,hf.bounds.upper_const,?_⟩
  have hi := S.lipschitz n hs.1 le_rfl
  rw [S.initial,sub_zero,abs_of_nonneg hs.1] at hi
  exact hi.trans ((le_div_iff₀' hL).mp hs.2)

theorem no_burst (h : ∀ n, ∀ s ∈ Metric.ball t δ, ∀ v, paths n s v ≤ M) (hδ : 0 < δ) :
    ¬ Burst paths t := by
  intro he
  obtain ⟨n,s,hs,v,hv⟩ := (he δ hδ M).exists
  exact hv.not_ge (h n s hs v)

theorem burst_after (h : ∀ n, ∀ s ∈ Icc 0 T, ∀ v, paths n s v ≤ M)
    (ht : 0 < t) (he : Burst paths t) : T ≤ t := by
  by_contra! hh
  apply no_burst (paths := paths) (M := M) ?_ (lt_min ht (sub_pos.mpr hh)) he
  intro n s hs v
  rw [Metric.mem_ball,Real.dist_eq,lt_min_iff,abs_lt,abs_lt] at hs
  exact h n s ⟨by linarith only [hs.1.1],by linarith only [hs.2.2]⟩ v

theorem burst_before (h : ∀ n, ∀ s ≥ T, ∀ v, paths n s v ≤ M)
    (he : Burst paths t) : t ≤ T := by
  by_contra! hh
  apply no_burst (paths := paths) (M := M) ?_ (sub_pos.mpr hh) he
  intro n s hs v
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
  exact h n s (by linarith only [hs.1]) v

theorem compact_burst (h₀ : ∀ n, ∀ s ∈ Icc 0 τ, ∀ v, paths n s v ≤ M)
    (h₁ : ∀ n, ∀ s ≥ T, ∀ v, paths n s v ≤ K)
    (hτ : 0 < τ) : IsCompact {t | 0 < t ∧ Burst paths t} := by
  have he : {t | 0 < t ∧ Burst paths t} = Icc τ T ∩ {t | Burst paths t} :=
    Set.ext fun _ => ⟨fun h =>
      ⟨⟨burst_after h₀ h.1 h.2,burst_before h₁ h.2⟩,h.2⟩,fun h =>
      ⟨hτ.trans_le h.1.1,h.2⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (closed_burst paths)

end FengWangKac.Boltzmann.Continuation.Partial

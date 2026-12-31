import FengWangKac.BoltzmannHSUpComparison

/-! # The full sequence detects the initial lifespan -/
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
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity

/-- Bounds for all approximating paths hold throughout any closed initial
interval of strong existence, in the entire very soft range. -/
theorem Solvable.bounds (he : Solvable b γ f T) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Scheme b γ f) :
    ∃ M > (0:ℝ), ∀ n, ∀ t ∈ Icc 0 T, ∀ v, S.path n t v ≤ M := by
  obtain ⟨q,c,K,r,A,B,hi,hq⟩ := he
  obtain ⟨M,hM,δ,hδ,hm⟩ := stay_bounded S.soft hb
    (add_pos b.second_pos S.extra.second_pos) f K K
  obtain ⟨N,hN⟩ := eventually_atTop.1 (scheme_distance S
    (regular_path hq S.base.folded S.soft) hi hδ)
  have ht (n : ℕ) : ∃ X, ∀ t ∈ Icc 0 T, ∀ v, S.path n t v ≤ X := by
    obtain ⟨_,X,_,_,_,hu⟩ := S.regular n T hq.time
    exact ⟨X,fun t ht => (hu.slice _ ht).bounds.upper_const⟩
  choose X hx using ht
  obtain ⟨U,hU⟩ := ((finite_Iio N).image X).exists_le
  refine ⟨max M U,lt_max_of_lt_left hM,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact fun t ht v => (hx n t ht v).trans ((hU _ ⟨n,hn,rfl⟩).trans (le_max_right _ _))
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T hq.time
  have h₀ : ∀ v, S.path n 0 v ≤ K := by
    rw [S.initial,← hi]
    exact (hq.slice _ (left_mem_Icc.mpr hq.time)).bounds.upper_const
  have hh (t) (ht : t ∈ Icc 0 T) : Close (S.path n t) K δ :=
    ⟨q t,(hq.slice _ ht).density.integrable,fun v => ((hq.slice _ ht).density.pos v).le,
      (hq.slice _ ht).bounds.upper_const,(hN n hn t ht).le⟩
  exact fun t ht v => (hm (Dominates.of_scheme S n) (S.kinetic n)
    (exponent_range S.below n).1.le (S.gap n) (Scheme.square γ n) hu (S.initial n)
    (left_mem_Icc.mpr hq.time) h₀ hh t ht v).trans (le_max_left _ _)

/-- Even occasional boundedness of the approximants on an initial time
segment forces strong existence on the whole segment. -/
theorem solvable_of_frequently (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Scheme b γ f) (hT : 0 < T)
    (he : ∃ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ v, S.path n t v ≤ M) :
    Solvable b γ f T := by
  have hC := (le_max_left C M).trans_lt (lt_add_one (max C M))
  have hM := (le_max_right C M).trans_lt (lt_add_one (max C M))
  obtain ⟨τ,hτ,q,c,K,r,B,hi,hq,hs⟩ := datum_stopped hf hb S.soft hC hT
  have ht := scheme_transfer S hq hi (right_mem_Icc.mpr hτ.1.le)
    (he.mono fun _ hn => hn τ ⟨hτ.1.le,hτ.2⟩)
  have hh := hτ.2.eq_or_lt.resolve_right fun hlt => no_contact hM ht (hs hlt)
  subst τ
  exact ⟨q,c,K,r,L+1,B,hi,hq⟩

theorem first_burst (hf : Datum f C a L) (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) (h : S.Limit φ u) (ht : IsLeast (singular u) t)
    (S' : Scheme b γ f) :
    IsLeast {t | 0 < t ∧ Burst S'.path t} t := by
  have he := ((first_iff hf H hb h).mp ht).2
  have hT := ht.1.1
  constructor
  · refine ⟨ht.1.1,fun δ hδ M => ?_⟩
    obtain ⟨s,hs,hs'⟩ := exists_between (show max (0:ℝ) (t-δ) < t from
      max_lt hT (sub_lt_self _ hδ))
    obtain ⟨K,_,hk⟩ := ((he s (lt_of_le_of_lt (le_max_left _ _) hs)).mpr hs').bounds hb S'
    have hn : ¬Solvable b γ f t := fun hx => (lt_irrefl t) ((he t hT).mp hx)
    have hl : ∀ᶠ n in atTop, ¬∀ r ∈ Icc 0 t, ∀ v, S'.path n r v ≤ max M K :=
      not_frequently.mp fun h' => hn (solvable_of_frequently hf hb S' hT h')
    filter_upwards [hl] with n hn'
    push_neg at hn'
    obtain ⟨r,hr,v,hv⟩ := hn'
    have hr' : s < r := by_contra fun hsr =>
      hv.not_ge ((hk n r ⟨hr.1,le_of_not_gt hsr⟩ v).trans (le_max_right _ _))
    refine ⟨r,?_,v,(le_max_left _ _).trans_lt hv⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hr',(le_max_right _ _).trans_lt hs],by linarith only [hr.2,hδ]⟩
  rintro r ⟨hr,hb'⟩
  by_contra! hr'
  obtain ⟨s,hs,hs'⟩ := exists_between hr'
  obtain ⟨M,_,hm⟩ := ((he s (hr.trans hs)).mpr hs').bounds hb S'
  obtain ⟨n,d,hd,v,hv⟩ := (hb' (min r (s-r)) (lt_min hr (sub_pos.mpr hs)) M).exists
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hd
  exact hv.not_ge (hm n d ⟨by linarith only [hd.1,min_le_left r (s-r)],
    by linarith only [hd.2,min_le_right r (s-r)]⟩ v)

end FengWangKac.Boltzmann.Continuation.Partial

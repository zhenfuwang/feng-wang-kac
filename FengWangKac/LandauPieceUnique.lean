import FengWangKac.LandauPieceMaximum

/-! # Uniqueness on finite intervals by a two-sided comparison -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem distance_le : distance u b d t v ≤ m ↔ |u t v - b t v| ≤ exp (d*t)*m*weight 2 v := by
  rw [distance,div_le_iff₀ (weight_pos _ _),neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_assoc]

theorem distance_eq : distance u b d t v = m ↔ |u t v - b t v| = exp (d*t)*m*weight 2 v := by
  rw [distance,div_eq_iff (weight_pos _ _).ne',neg_mul,exp_neg,inv_mul_eq_div,div_eq_iff (exp_pos _).ne',mul_comm (m*_ ),mul_assoc]

theorem Piece.no_touch (hu : Piece u T K) (hb : Piece b T K) (ht : t ∈ Ioo 0 T)
    (hc : WeightBound C) (hC : 0 < C) (hm : 0 < m)
    (hh : ∀ r ∈ Icc 0 t, ∀ w, distance u b (rate C K) r w ≤ m)
    (he : u t v - b t v = exp (rate C K*t)*m*weight 2 v) : False := by
  let d := rate C K
  have hd : Bounded (u t - b t) (exp (d*t)*m) :=
    fun x => distance_le.mp (hh _ (right_mem_Icc.mpr ht.1.le) x)
  have hi := hu.contact hb ht hc hC hd (mul_pos (exp_pos _) hm) he
  have ha := (((hasDerivAt_id' t).const_mul d).exp.mul_const m).mul_const (weight 2 v)
  have hj := ((hu.equation _ ht v).sub (hb.equation _ ht v)).sub ha
  have hx := time_nonneg_at_max ht.1 hj.differentiableAt (by
    intro r hr
    have hq := (le_abs_self _).trans (distance_le.mp (hh r hr v))
    change u r v - b r v - exp (rate C K*r)*m*weight 2 v ≤
      u t v - b t v - exp (rate C K*t)*m*weight 2 v
    linarith only [he,hq])
  rw [hj.deriv] at hx
  unfold d at hx
  linarith only [hx,hi]

theorem Piece.interior_unique (hu : Piece u T K) (hb : Piece b T K) (he : u 0 = b 0)
    (hs : s ∈ Ioo 0 T) (v : Velocity) : u s v = b s v := by
  obtain ⟨C,hC,hc⟩ := weight_laplacian 2
  let d := rate C K
  have hd : 0 < d := rate_pos hC hu.size
  by_contra hne
  have hp : 0 < distance u b d s v :=
    div_pos (mul_pos (exp_pos _) (abs_pos.mpr (sub_ne_zero.mpr hne))) (weight_pos _ _)
  have hi (w) : distance u b d 0 w ≤ 0 := by simp [distance,he]
  obtain ⟨t,ht,w,hw,hh⟩ := maximum (hu.distance_cont hb hs.2.le d)
    (fun _ hr => hu.distance_bound hb hd.le ⟨hr.1,hr.2.trans hs.2.le⟩) hi hs.1 hp
  have ht' : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans_lt hs.2⟩
  let m := distance u b d t w
  have ha (r) (hr : r ∈ Icc 0 t) := hh r ⟨hr.1,hr.2.trans ht.2⟩
  have hx : |u t w - b t w| = exp (d*t)*m*weight 2 w := distance_eq.mp rfl
  rcases le_total (b t w) (u t w) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx
    exact hu.no_touch hb ht' hc hC hw ha hx
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hx
  exact hb.no_touch hu ht' hc hC hw (fun r hr x => by
    rw [distance,abs_sub_comm]
    exact ha r hr x) hx

theorem Piece.continuous_time (hu : Piece u T K) (v : Velocity) :
    ContinuousOn (fun t => u t v) (Icc 0 T) :=
  hu.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ _⟩)

theorem Piece.unique (hu : Piece u T K) (hb : Piece b T L) (he : u 0 = b 0) :
    EqOn u b (Icc 0 T) := by
  have h₁ := hu.weaken hu.time le_rfl (le_max_left K L)
  have h₂ := hb.weaken hb.time le_rfl (le_max_right K L)
  intro t ht
  funext v
  have hi : EqOn (fun s => u s v) (fun s => b s v) (Ioo 0 T) :=
    fun _ hs => h₁.interior_unique h₂ he hs v
  exact hi.of_subset_closure (hu.continuous_time v) (hb.continuous_time v) Ioo_subset_Icc_self
    (by rw [closure_Ioo hu.time.ne]) ht

end Landau

end FengWangKac

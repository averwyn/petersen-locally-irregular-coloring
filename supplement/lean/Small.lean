import CasesA
import CasesB
import CasesC
import CasesD
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace GP
theorem r5_14 (n : Int) (l : 5≤n) (u : n<14) : Done n := by
  have hn : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n5
  · exact n6
  · exact n7
  · exact n8
  · exact n9
  · exact n10
  · exact n11
  · exact n12
  · exact n13
theorem r14_24 (n : Int) (l : 14≤n) (u : n<24) : Done n := by
  have hn : n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n14
  · exact n15
  · exact n16
  · exact n17
  · exact n18
  · exact n19
  · exact n20
  · exact n21
  · exact n22
  · exact n23
theorem r5_24 (n : Int) (l : 5≤n) (u : n<24) : Done n := by
  by_cases e : n < 14
  · exact r5_14 n l e
  · exact r14_24 n (by omega) u
theorem r24_34 (n : Int) (l : 24≤n) (u : n<34) : Done n := by
  have hn : n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 ∨ n=32 ∨ n=33 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n24
  · exact n25
  · exact n26
  · exact n27
  · exact n28
  · exact n29
  · exact n30
  · exact n31
  · exact n32
  · exact n33
theorem r34_44 (n : Int) (l : 34≤n) (u : n<44) : Done n := by
  have hn : n=34 ∨ n=35 ∨ n=36 ∨ n=37 ∨ n=38 ∨ n=39 ∨ n=40 ∨ n=41 ∨ n=42 ∨ n=43 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n34
  · exact n35
  · exact n36
  · exact n37
  · exact n38
  · exact n39
  · exact n40
  · exact n41
  · exact n42
  · exact n43
theorem r24_44 (n : Int) (l : 24≤n) (u : n<44) : Done n := by
  by_cases e : n < 34
  · exact r24_34 n l e
  · exact r34_44 n (by omega) u
theorem r5_44 (n : Int) (l : 5≤n) (u : n<44) : Done n := by
  by_cases e : n < 24
  · exact r5_24 n l e
  · exact r24_44 n (by omega) u
theorem r44_53 (n : Int) (l : 44≤n) (u : n<53) : Done n := by
  have hn : n=44 ∨ n=45 ∨ n=46 ∨ n=47 ∨ n=48 ∨ n=49 ∨ n=50 ∨ n=51 ∨ n=52 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n44
  · exact n45
  · exact n46
  · exact n47
  · exact n48
  · exact n49
  · exact n50
  · exact n51
  · exact n52
theorem r53_63 (n : Int) (l : 53≤n) (u : n<63) : Done n := by
  have hn : n=53 ∨ n=54 ∨ n=55 ∨ n=56 ∨ n=57 ∨ n=58 ∨ n=59 ∨ n=60 ∨ n=61 ∨ n=62 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n53
  · exact n54
  · exact n55
  · exact n56
  · exact n57
  · exact n58
  · exact n59
  · exact n60
  · exact n61
  · exact n62
theorem r44_63 (n : Int) (l : 44≤n) (u : n<63) : Done n := by
  by_cases e : n < 53
  · exact r44_53 n l e
  · exact r53_63 n (by omega) u
theorem r63_73 (n : Int) (l : 63≤n) (u : n<73) : Done n := by
  have hn : n=63 ∨ n=64 ∨ n=65 ∨ n=66 ∨ n=67 ∨ n=68 ∨ n=69 ∨ n=70 ∨ n=71 ∨ n=72 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n63
  · exact n64
  · exact n65
  · exact n66
  · exact n67
  · exact n68
  · exact n69
  · exact n70
  · exact n71
  · exact n72
theorem r73_83 (n : Int) (l : 73≤n) (u : n<83) : Done n := by
  have hn : n=73 ∨ n=74 ∨ n=75 ∨ n=76 ∨ n=77 ∨ n=78 ∨ n=79 ∨ n=80 ∨ n=81 ∨ n=82 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n73
  · exact n74
  · exact n75
  · exact n76
  · exact n77
  · exact n78
  · exact n79
  · exact n80
  · exact n81
  · exact n82
theorem r63_83 (n : Int) (l : 63≤n) (u : n<83) : Done n := by
  by_cases e : n < 73
  · exact r63_73 n l e
  · exact r73_83 n (by omega) u
theorem r44_83 (n : Int) (l : 44≤n) (u : n<83) : Done n := by
  by_cases e : n < 63
  · exact r44_63 n l e
  · exact r63_83 n (by omega) u
theorem r5_83 (n : Int) (l : 5≤n) (u : n<83) : Done n := by
  by_cases e : n < 44
  · exact r5_44 n l e
  · exact r44_83 n (by omega) u
theorem r83_92 (n : Int) (l : 83≤n) (u : n<92) : Done n := by
  have hn : n=83 ∨ n=84 ∨ n=85 ∨ n=86 ∨ n=87 ∨ n=88 ∨ n=89 ∨ n=90 ∨ n=91 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n83
  · exact n84
  · exact n85
  · exact n86
  · exact n87
  · exact n88
  · exact n89
  · exact n90
  · exact n91
theorem r92_102 (n : Int) (l : 92≤n) (u : n<102) : Done n := by
  have hn : n=92 ∨ n=93 ∨ n=94 ∨ n=95 ∨ n=96 ∨ n=97 ∨ n=98 ∨ n=99 ∨ n=100 ∨ n=101 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n92
  · exact n93
  · exact n94
  · exact n95
  · exact n96
  · exact n97
  · exact n98
  · exact n99
  · exact n100
  · exact n101
theorem r83_102 (n : Int) (l : 83≤n) (u : n<102) : Done n := by
  by_cases e : n < 92
  · exact r83_92 n l e
  · exact r92_102 n (by omega) u
theorem r102_112 (n : Int) (l : 102≤n) (u : n<112) : Done n := by
  have hn : n=102 ∨ n=103 ∨ n=104 ∨ n=105 ∨ n=106 ∨ n=107 ∨ n=108 ∨ n=109 ∨ n=110 ∨ n=111 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n102
  · exact n103
  · exact n104
  · exact n105
  · exact n106
  · exact n107
  · exact n108
  · exact n109
  · exact n110
  · exact n111
theorem r112_122 (n : Int) (l : 112≤n) (u : n<122) : Done n := by
  have hn : n=112 ∨ n=113 ∨ n=114 ∨ n=115 ∨ n=116 ∨ n=117 ∨ n=118 ∨ n=119 ∨ n=120 ∨ n=121 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n112
  · exact n113
  · exact n114
  · exact n115
  · exact n116
  · exact n117
  · exact n118
  · exact n119
  · exact n120
  · exact n121
theorem r102_122 (n : Int) (l : 102≤n) (u : n<122) : Done n := by
  by_cases e : n < 112
  · exact r102_112 n l e
  · exact r112_122 n (by omega) u
theorem r83_122 (n : Int) (l : 83≤n) (u : n<122) : Done n := by
  by_cases e : n < 102
  · exact r83_102 n l e
  · exact r102_122 n (by omega) u
theorem r122_132 (n : Int) (l : 122≤n) (u : n<132) : Done n := by
  have hn : n=122 ∨ n=123 ∨ n=124 ∨ n=125 ∨ n=126 ∨ n=127 ∨ n=128 ∨ n=129 ∨ n=130 ∨ n=131 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n122
  · exact n123
  · exact n124
  · exact n125
  · exact n126
  · exact n127
  · exact n128
  · exact n129
  · exact n130
  · exact n131
theorem r132_142 (n : Int) (l : 132≤n) (u : n<142) : Done n := by
  have hn : n=132 ∨ n=133 ∨ n=134 ∨ n=135 ∨ n=136 ∨ n=137 ∨ n=138 ∨ n=139 ∨ n=140 ∨ n=141 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n132
  · exact n133
  · exact n134
  · exact n135
  · exact n136
  · exact n137
  · exact n138
  · exact n139
  · exact n140
  · exact n141
theorem r122_142 (n : Int) (l : 122≤n) (u : n<142) : Done n := by
  by_cases e : n < 132
  · exact r122_132 n l e
  · exact r132_142 n (by omega) u
theorem r142_152 (n : Int) (l : 142≤n) (u : n<152) : Done n := by
  have hn : n=142 ∨ n=143 ∨ n=144 ∨ n=145 ∨ n=146 ∨ n=147 ∨ n=148 ∨ n=149 ∨ n=150 ∨ n=151 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n142
  · exact n143
  · exact n144
  · exact n145
  · exact n146
  · exact n147
  · exact n148
  · exact n149
  · exact n150
  · exact n151
theorem r152_162 (n : Int) (l : 152≤n) (u : n<162) : Done n := by
  have hn : n=152 ∨ n=153 ∨ n=154 ∨ n=155 ∨ n=156 ∨ n=157 ∨ n=158 ∨ n=159 ∨ n=160 ∨ n=161 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n152
  · exact n153
  · exact n154
  · exact n155
  · exact n156
  · exact n157
  · exact n158
  · exact n159
  · exact n160
  · exact n161
theorem r142_162 (n : Int) (l : 142≤n) (u : n<162) : Done n := by
  by_cases e : n < 152
  · exact r142_152 n l e
  · exact r152_162 n (by omega) u
theorem r122_162 (n : Int) (l : 122≤n) (u : n<162) : Done n := by
  by_cases e : n < 142
  · exact r122_142 n l e
  · exact r142_162 n (by omega) u
theorem r83_162 (n : Int) (l : 83≤n) (u : n<162) : Done n := by
  by_cases e : n < 122
  · exact r83_122 n l e
  · exact r122_162 n (by omega) u
theorem r5_162 (n : Int) (l : 5≤n) (u : n<162) : Done n := by
  by_cases e : n < 83
  · exact r5_83 n l e
  · exact r83_162 n (by omega) u
theorem r162_171 (n : Int) (l : 162≤n) (u : n<171) : Done n := by
  have hn : n=162 ∨ n=163 ∨ n=164 ∨ n=165 ∨ n=166 ∨ n=167 ∨ n=168 ∨ n=169 ∨ n=170 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n162
  · exact n163
  · exact n164
  · exact n165
  · exact n166
  · exact n167
  · exact n168
  · exact n169
  · exact n170
theorem r171_181 (n : Int) (l : 171≤n) (u : n<181) : Done n := by
  have hn : n=171 ∨ n=172 ∨ n=173 ∨ n=174 ∨ n=175 ∨ n=176 ∨ n=177 ∨ n=178 ∨ n=179 ∨ n=180 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n171
  · exact n172
  · exact n173
  · exact n174
  · exact n175
  · exact n176
  · exact n177
  · exact n178
  · exact n179
  · exact n180
theorem r162_181 (n : Int) (l : 162≤n) (u : n<181) : Done n := by
  by_cases e : n < 171
  · exact r162_171 n l e
  · exact r171_181 n (by omega) u
theorem r181_191 (n : Int) (l : 181≤n) (u : n<191) : Done n := by
  have hn : n=181 ∨ n=182 ∨ n=183 ∨ n=184 ∨ n=185 ∨ n=186 ∨ n=187 ∨ n=188 ∨ n=189 ∨ n=190 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n181
  · exact n182
  · exact n183
  · exact n184
  · exact n185
  · exact n186
  · exact n187
  · exact n188
  · exact n189
  · exact n190
theorem r191_201 (n : Int) (l : 191≤n) (u : n<201) : Done n := by
  have hn : n=191 ∨ n=192 ∨ n=193 ∨ n=194 ∨ n=195 ∨ n=196 ∨ n=197 ∨ n=198 ∨ n=199 ∨ n=200 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n191
  · exact n192
  · exact n193
  · exact n194
  · exact n195
  · exact n196
  · exact n197
  · exact n198
  · exact n199
  · exact n200
theorem r181_201 (n : Int) (l : 181≤n) (u : n<201) : Done n := by
  by_cases e : n < 191
  · exact r181_191 n l e
  · exact r191_201 n (by omega) u
theorem r162_201 (n : Int) (l : 162≤n) (u : n<201) : Done n := by
  by_cases e : n < 181
  · exact r162_181 n l e
  · exact r181_201 n (by omega) u
theorem r201_211 (n : Int) (l : 201≤n) (u : n<211) : Done n := by
  have hn : n=201 ∨ n=202 ∨ n=203 ∨ n=204 ∨ n=205 ∨ n=206 ∨ n=207 ∨ n=208 ∨ n=209 ∨ n=210 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n201
  · exact n202
  · exact n203
  · exact n204
  · exact n205
  · exact n206
  · exact n207
  · exact n208
  · exact n209
  · exact n210
theorem r211_221 (n : Int) (l : 211≤n) (u : n<221) : Done n := by
  have hn : n=211 ∨ n=212 ∨ n=213 ∨ n=214 ∨ n=215 ∨ n=216 ∨ n=217 ∨ n=218 ∨ n=219 ∨ n=220 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n211
  · exact n212
  · exact n213
  · exact n214
  · exact n215
  · exact n216
  · exact n217
  · exact n218
  · exact n219
  · exact n220
theorem r201_221 (n : Int) (l : 201≤n) (u : n<221) : Done n := by
  by_cases e : n < 211
  · exact r201_211 n l e
  · exact r211_221 n (by omega) u
theorem r221_231 (n : Int) (l : 221≤n) (u : n<231) : Done n := by
  have hn : n=221 ∨ n=222 ∨ n=223 ∨ n=224 ∨ n=225 ∨ n=226 ∨ n=227 ∨ n=228 ∨ n=229 ∨ n=230 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n221
  · exact n222
  · exact n223
  · exact n224
  · exact n225
  · exact n226
  · exact n227
  · exact n228
  · exact n229
  · exact n230
theorem r231_241 (n : Int) (l : 231≤n) (u : n<241) : Done n := by
  have hn : n=231 ∨ n=232 ∨ n=233 ∨ n=234 ∨ n=235 ∨ n=236 ∨ n=237 ∨ n=238 ∨ n=239 ∨ n=240 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n231
  · exact n232
  · exact n233
  · exact n234
  · exact n235
  · exact n236
  · exact n237
  · exact n238
  · exact n239
  · exact n240
theorem r221_241 (n : Int) (l : 221≤n) (u : n<241) : Done n := by
  by_cases e : n < 231
  · exact r221_231 n l e
  · exact r231_241 n (by omega) u
theorem r201_241 (n : Int) (l : 201≤n) (u : n<241) : Done n := by
  by_cases e : n < 221
  · exact r201_221 n l e
  · exact r221_241 n (by omega) u
theorem r162_241 (n : Int) (l : 162≤n) (u : n<241) : Done n := by
  by_cases e : n < 201
  · exact r162_201 n l e
  · exact r201_241 n (by omega) u
theorem r241_250 (n : Int) (l : 241≤n) (u : n<250) : Done n := by
  have hn : n=241 ∨ n=242 ∨ n=243 ∨ n=244 ∨ n=245 ∨ n=246 ∨ n=247 ∨ n=248 ∨ n=249 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n241
  · exact n242
  · exact n243
  · exact n244
  · exact n245
  · exact n246
  · exact n247
  · exact n248
  · exact n249
theorem r250_260 (n : Int) (l : 250≤n) (u : n<260) : Done n := by
  have hn : n=250 ∨ n=251 ∨ n=252 ∨ n=253 ∨ n=254 ∨ n=255 ∨ n=256 ∨ n=257 ∨ n=258 ∨ n=259 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n250
  · exact n251
  · exact n252
  · exact n253
  · exact n254
  · exact n255
  · exact n256
  · exact n257
  · exact n258
  · exact n259
theorem r241_260 (n : Int) (l : 241≤n) (u : n<260) : Done n := by
  by_cases e : n < 250
  · exact r241_250 n l e
  · exact r250_260 n (by omega) u
theorem r260_270 (n : Int) (l : 260≤n) (u : n<270) : Done n := by
  have hn : n=260 ∨ n=261 ∨ n=262 ∨ n=263 ∨ n=264 ∨ n=265 ∨ n=266 ∨ n=267 ∨ n=268 ∨ n=269 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n260
  · exact n261
  · exact n262
  · exact n263
  · exact n264
  · exact n265
  · exact n266
  · exact n267
  · exact n268
  · exact n269
theorem r270_280 (n : Int) (l : 270≤n) (u : n<280) : Done n := by
  have hn : n=270 ∨ n=271 ∨ n=272 ∨ n=273 ∨ n=274 ∨ n=275 ∨ n=276 ∨ n=277 ∨ n=278 ∨ n=279 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n270
  · exact n271
  · exact n272
  · exact n273
  · exact n274
  · exact n275
  · exact n276
  · exact n277
  · exact n278
  · exact n279
theorem r260_280 (n : Int) (l : 260≤n) (u : n<280) : Done n := by
  by_cases e : n < 270
  · exact r260_270 n l e
  · exact r270_280 n (by omega) u
theorem r241_280 (n : Int) (l : 241≤n) (u : n<280) : Done n := by
  by_cases e : n < 260
  · exact r241_260 n l e
  · exact r260_280 n (by omega) u
theorem r280_290 (n : Int) (l : 280≤n) (u : n<290) : Done n := by
  have hn : n=280 ∨ n=281 ∨ n=282 ∨ n=283 ∨ n=284 ∨ n=285 ∨ n=286 ∨ n=287 ∨ n=288 ∨ n=289 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n280
  · exact n281
  · exact n282
  · exact n283
  · exact n284
  · exact n285
  · exact n286
  · exact n287
  · exact n288
  · exact n289
theorem r290_300 (n : Int) (l : 290≤n) (u : n<300) : Done n := by
  have hn : n=290 ∨ n=291 ∨ n=292 ∨ n=293 ∨ n=294 ∨ n=295 ∨ n=296 ∨ n=297 ∨ n=298 ∨ n=299 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n290
  · exact n291
  · exact n292
  · exact n293
  · exact n294
  · exact n295
  · exact n296
  · exact n297
  · exact n298
  · exact n299
theorem r280_300 (n : Int) (l : 280≤n) (u : n<300) : Done n := by
  by_cases e : n < 290
  · exact r280_290 n l e
  · exact r290_300 n (by omega) u
theorem r300_310 (n : Int) (l : 300≤n) (u : n<310) : Done n := by
  have hn : n=300 ∨ n=301 ∨ n=302 ∨ n=303 ∨ n=304 ∨ n=305 ∨ n=306 ∨ n=307 ∨ n=308 ∨ n=309 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n300
  · exact n301
  · exact n302
  · exact n303
  · exact n304
  · exact n305
  · exact n306
  · exact n307
  · exact n308
  · exact n309
theorem r310_320 (n : Int) (l : 310≤n) (u : n<320) : Done n := by
  have hn : n=310 ∨ n=311 ∨ n=312 ∨ n=313 ∨ n=314 ∨ n=315 ∨ n=316 ∨ n=317 ∨ n=318 ∨ n=319 := by omega
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n310
  · exact n311
  · exact n312
  · exact n313
  · exact n314
  · exact n315
  · exact n316
  · exact n317
  · exact n318
  · exact n319
theorem r300_320 (n : Int) (l : 300≤n) (u : n<320) : Done n := by
  by_cases e : n < 310
  · exact r300_310 n l e
  · exact r310_320 n (by omega) u
theorem r280_320 (n : Int) (l : 280≤n) (u : n<320) : Done n := by
  by_cases e : n < 300
  · exact r280_300 n l e
  · exact r300_320 n (by omega) u
theorem r241_320 (n : Int) (l : 241≤n) (u : n<320) : Done n := by
  by_cases e : n < 280
  · exact r241_280 n l e
  · exact r280_320 n (by omega) u
theorem r162_320 (n : Int) (l : 162≤n) (u : n<320) : Done n := by
  by_cases e : n < 241
  · exact r162_241 n l e
  · exact r241_320 n (by omega) u
theorem r5_320 (n : Int) (l : 5≤n) (u : n<320) : Done n := by
  by_cases e : n < 162
  · exact r5_162 n l e
  · exact r162_320 n (by omega) u

theorem allPaint (n : Int) : Done n := by
  intro k a b
  by_cases h : n < 320
  · have hn : 5 ≤ n := by unfold Admissible at a;omega
    exact r5_320 n hn h k a b
  · exact large a (by omega)
end GP

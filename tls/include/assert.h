/* The C parts of the library `ring` expect this from an operating system. We have none, so
   user/build.sh offers these files instead. The checks here are only for its developers. */
#pragma once
#define assert(condition) ((void)0)
